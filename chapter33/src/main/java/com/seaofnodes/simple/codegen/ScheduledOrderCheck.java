package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.node.*;
import java.util.*;

/**
 *
 *  Theory role: audits that scheduling did not move a use across
 *  the zero-&gt;freed transition.  The frontier proof is about graph
 *  edges; this check is about the order code actually runs in.
 * Scheduled-order check for inserted frees.
 *
 * <p>The graph-level totality checker reasons about frontier edges:
 * a free on an edge after the last may-use block is correct in the
 * graph. It cannot see scheduling motion. GlobalCodeMotion places
 * data nodes into blocks and ListScheduler orders them within a
 * block; a load whose block placement sinks past an inserted free
 * is a use-after-free in native code even though every graph-level
 * rule passed (phiuse, Dec 11 2026: {@code free(b)} scheduled in
 * L252, {@code t266 = b->n} in the after-free block L377, because
 * the free consumed a different memory slice than the load, so the
 * load had no anti-dependence on the free).
 *
 * <p>This checker runs on a graph already driven to LocalSched
 * (the same scheduled graph the C listing renders). For every
 * inserted FreeNode and every recorded use node of its site
 * (Load/Store/Call/Return) in the same function, it reports a
 * violation when the use schedules strictly after the free --
 * block order in {@code code._cfg}, then ListScheduler order
 * within the block head's outputs -- AND the free's block
 * dominates the use's block, i.e. every path to the use executes
 * the free first. A use on a sibling branch that merely sorts
 * later in RPO is not a violation. OLD-instance loop frees are
 * exempt, as in the totality checker: they free the previous
 * iteration's object, and a use scheduled after them in the loop
 * body reads the current instance.
 *
 * <p>The verdict is reported separately from totality
 * ("scheduled-order check: N violation(s)") rather than folded
 * into it: totality is a graph property checked every CEGAR
 * iteration, while this check needs a scheduled graph, which
 * mutates the IR and so can only run once, after Eval2, on the
 * final iteration's graph.
 */
public final class ScheduledOrderCheck {

    /** One violation, in display form. */
    public record Violation(String text) {}

    private ScheduledOrderCheck() {}

    /** Check a LocalSched graph. Returns violation texts (capped
     *  display is the caller's job; the list itself is complete). */
    public static List<String> check(CodeGen code,
                                     List<FreeInsertion.SiteOutcome> sites,
                                     Map<PointsTo.Site,Set<Node>> useNodes) {
        // Scheduled position per statement node: (block index in
        // code._cfg, index in the block head's outputs). A node's
        // block is the head whose outputs contain it -- the same
        // assignment the C listing renders.
        Map<Node,long[]> pos = new IdentityHashMap<>();
        Map<Node,CFGNode> blockOf = new IdentityHashMap<>();
        for( int bi=0; bi<code._cfg.size(); bi++ ) {
            CFGNode head = code._cfg.at(bi);
            if( head==null || !head.blockHead() ) continue;
            for( int i=0; i<head.nOuts(); i++ ) {
                Node n = head.out(i);
                if( n==null || pos.containsKey(n) ) continue;
                if( !(n instanceof LoadNode || n instanceof StoreNode
                      || n instanceof CallNode || n instanceof ReturnNode
                      || n instanceof NewNode) ) continue;
                pos.put(n, new long[]{bi, i});
                blockOf.put(n, head);
            }
        }

        // CFG successors + enclosing function, mirroring
        // BeforeAfterCListing's construction (whole-program CFG; a Return's
        // successor is the caller's CallEnd, so function assignment
        // stops at Returns).
        List<Node> all = new ArrayList<>();
        code._start.walk(n -> { all.add(n); return null; });
        Map<CFGNode,List<CFGNode>> succ = new IdentityHashMap<>();
        for( Node n : all )
            if( n instanceof CFGNode c ) succ.put(c, new ArrayList<>());
        for( Node n : all ) {
            if( !(n instanceof CFGNode c) ) continue;
            if( c instanceof StopNode || c instanceof StopCUNode ) continue;
            for( int i=0; i<c.nOuts(); i++ ) {
                Node o = c.out(i);
                if( !(o instanceof CFGNode s) || !succ.containsKey(s) ) continue;
                if( s instanceof XCtrlNode || s == code._start ) continue;
                if( s instanceof FunNode ) continue;
                if( s instanceof StopNode || s instanceof StopCUNode ) continue;
                if( !succ.get(c).contains(s) ) succ.get(c).add(s);
            }
        }
        Map<CFGNode,FunNode> funOf = new IdentityHashMap<>();
        for( Node n : all ) {
            if( !(n instanceof FunNode f) ) continue;
            Deque<CFGNode> work = new ArrayDeque<>(List.of(f));
            while( !work.isEmpty() ) {
                CFGNode c = work.pop();
                if( funOf.putIfAbsent(c, f)!=null ) continue;
                if( c instanceof ReturnNode ) continue;
                work.addAll(succ.getOrDefault(c, List.of()));
            }
        }

        // Dominated-block sets, computed lazily per free block by
        // reachability (same definition as FreeInsertion.dominates:
        // reachable from dom, not reachable from the function entry
        // without passing through dom).
        Map<CFGNode,Set<CFGNode>> domCache = new IdentityHashMap<>();

        List<String> out = new ArrayList<>();
        Set<String> seen = new HashSet<>();
        for( FreeInsertion.SiteOutcome rec : sites ) {
            Set<Node> uses = useNodes.getOrDefault(rec.site, Set.of());
            if( uses.isEmpty() ) continue;
            for( FreeInsertion.FreePlacement f : rec.frees ) {
                if( f.free==null || f.abandonmentOldInstance ) continue;
                long[] fp = pos.get(f.free);
                CFGNode fb = blockOf.get(f.free);
                if( fp==null || fb==null ) continue;
                FunNode ff = funOf.get(fb);
                if( ff==null ) continue;
                Set<CFGNode> dominated = domCache.computeIfAbsent(fb,
                    d -> dominatedSet(d, ff, succ, funOf));
                for( Node u : uses ) {
                    if( u==f.free || u instanceof FreeNode ) continue;
                    if( !(u instanceof LoadNode || u instanceof StoreNode
                          || u instanceof CallNode || u instanceof ReturnNode) ) continue;
                    long[] up = pos.get(u);
                    CFGNode ub = blockOf.get(u);
                    if( up==null || ub==null || funOf.get(ub)!=ff ) continue;
                    boolean after = up[0] > fp[0] || (up[0]==fp[0] && up[1] > fp[1]);
                    if( !after || !dominated.contains(ub) ) continue;
                    String text = "new#" + rec.decision.site._nid
                        + ": use " + u.getClass().getSimpleName() + "#" + u._nid
                        + " in L" + ub._nid + " schedules after free#" + f.free._nid
                        + " in L" + fb._nid + " (edge " + f.edge + ")";
                    if( seen.add(text) ) out.add(text);
                }
            }
        }
        out.sort(String::compareTo);
        return out;
    }

    private static Set<CFGNode> dominatedSet(CFGNode dom, FunNode fun,
                                             Map<CFGNode,List<CFGNode>> succ,
                                             Map<CFGNode,FunNode> funOf) {
        Set<CFGNode> fromDom = reachable(dom, fun, null, succ, funOf);
        Set<CFGNode> withoutDom = reachable(fun, fun, dom, succ, funOf);
        Set<CFGNode> out = Collections.newSetFromMap(new IdentityHashMap<>());
        for( CFGNode b : fromDom ) if( !withoutDom.contains(b) ) out.add(b);
        return out;
    }

    private static Set<CFGNode> reachable(CFGNode from, FunNode fun, CFGNode blocked,
                                          Map<CFGNode,List<CFGNode>> succ,
                                          Map<CFGNode,FunNode> funOf) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Deque<CFGNode> work = new ArrayDeque<>();
        if( from!=blocked ) work.add(from);
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            if( b==blocked || funOf.get(b)!=fun ) continue;
            if( !seen.add(b) ) continue;
            for( CFGNode s : succ.getOrDefault(b, List.of()) )
                if( s!=blocked ) work.add(s);
        }
        return seen;
    }
}
