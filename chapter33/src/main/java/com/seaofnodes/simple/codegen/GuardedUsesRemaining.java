package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.node.*;
import java.util.*;
import java.util.function.Function;

/** Statement-level positions and predicate-guarded may-use, on top of
 *
 *  Theory role: uses-remaining under branch guards, at statement
 *  granularity.  Guard resolution is the transition kind where
 *  potential uses are disproven by a branch outcome, so
 *  many-&gt;zero in one step is possible here and nowhere else.
 *  FirstNonUseAnalysis's block-level analysis.
 *
 *  <h2>Why block-level is not enough</h2>
 *  FirstNonUseAnalysis's frontier is a set of CFG edges between block heads: may-use
 *  goes true -&gt; false across the edge. That conflates everything that
 *  happens inside a block: a use in the middle of a block and a use at
 *  its end are the same "block may-use", and a free placed at a block
 *  edge needs a mem value and a ctrl shape the successor block may not
 *  supply (the "no mem value found at edge" and "successor ctrl input
 *  is not the edge source" skip classes). The first free point is a
 *  STATEMENT position -- after the last use statement, with that
 *  statement's mem value -- not a block edge.
 *
 *  <h2>Statement positions</h2>
 *  A statement is a mem/data node controlled by a block head
 *  ({@link #stmtOrder}). Within a block, statements are ordered by
 *  data dependency (topological order over intra-block def-use edges,
 *  {@code _nid} tiebreak). That is A valid execution order, not the
 *  source order: two independent statements in one block have no
 *  observable order, and the free-after-last-use splice only relies on
 *  the order of statements that share the mem chain or a data edge.
 *  {@link #memAfter} is the mem value live just after a statement: a
 *  Store is itself the mem value, a Call/New's mem is its idx-1 Proj,
 *  a Load/Return's mem is its mem input, a Phi's mem is its Region's
 *  MemPhi output (the entry mem).
 *
 *  <h2>Predicate-guarded may-use</h2>
 *  Plain may-use is backward reachability: a site may be used at a
 *  block iff some use is reachable from there. It carries no predicate,
 *  so it cannot tell a really-reachable use from one guarded by a
 *  branch condition that already failed on the path to it. Guarded
 *  may-use is the same backward fixpoint, but the state at a block is
 *  a set of <i>guards</i> -- one per path class -- where a guard is the
 *  conjunction of branch outcomes (If -&gt; CProj arm) along the path
 *  from the block to the use. A use blocks a free only if some guard
 *  under which it is reachable is <i>satisfiable</i>.
 *
 *  <p>Satisfiability, and the one soundness rule that matters: a guard
 *  containing both arms of the same If is contradictory -- UNLESS that
 *  If is inside a loop. A loop If executes once per iteration, so one
 *  path can take arm 0 in iteration <i>i</i> and arm 1 in iteration
 *  <i>i+1</i>; both arms on one guard is a real execution there, and
 *  pruning it would free an object a later iteration still uses. So
 *  loop Ifs never contradict (their literals are kept but ignored by
 *  the satisfiability test), and only non-loop Ifs prune. The CFG is
 *  assumed reducible (Simple's is), so "in a loop" (dominated by a
 *  LoopNode it can reach again) is the right test for "can execute
 *  twice on one path".
 *
 *  <p>Which predicates are tracked, exactly:
 *  <ul>
 *  <li>TRACKED: branch outcomes -- one literal per (If node, CProj
 *      arm) on the path from the block to the use. An explicit null
 *      check IS an If in this IR, so its arms are tracked exactly
 *      like any other branch; there is no separate null-ness lattice.</li>
 *  <li>NOT TRACKED: data values (no constant/range reasoning about
 *      the branch predicate itself -- a guard says "arm 1 was taken",
 *      never "x &gt; 0"), loop-trip counts, call-context sensitivity
 *      beyond the flat CFG, or anything about which iteration a use
 *      belongs to (that is recency, handled by the OLD/MR split).</li>
 *  </ul>
 *
 *  <p>Boundedness: guard-sets are subsumption-pruned (a guard that is
 *  a superset of another adds nothing -- the weaker guard already
 *  covers those executions) and capped at {@link #MAX_GUARDS} sets per
 *  (site, block); on overflow the state widens to the unconstrained
 *  guard (top), i.e. plain may-use -- pruning is lost, never soundness.
 *  A guard longer than {@link #MAX_GUARD_LITS} literals likewise widens
 *  to top.
 */
public final class GuardedUsesRemaining {

    /** Max guard-sets kept per (site, block); overflow widens to top. */
    public static final int MAX_GUARDS = 8;
    /** Max literals in one guard; overflow widens that guard to top. */
    public static final int MAX_GUARD_LITS = 16;

    /** One branch outcome: (If nid << 1) | arm. Opposite arm is l^1. */
    static int lit(int ifNid, int arm) { return (ifNid << 1) | arm; }

    private final List<Node> _all;
    private final List<CFGNode> _cfg;
    private final Map<CFGNode,List<CFGNode>> _succ;
    private final Map<CFGNode,List<CFGNode>> _pred;
    private final Map<PointsTo.Site,Set<Node>> _useNodes;
    private final Function<Node,CFGNode> _cfgOf;
    private final Function<CFGNode,Boolean> _inLoop;
    private final Map<Integer,Node> _byNid = new HashMap<>();
    /** If nids that lie inside a loop: their literals never contradict. */
    private final Set<Integer> _loopIfs = new HashSet<>();
    /** site -> blocks where it may be used (from _useNodes via _cfgOf). */
    private final Map<PointsTo.Site,Set<CFGNode>> _useBlocks = new IdentityHashMap<>();

    private final Map<CFGNode,List<Node>> _stmtOrderCache = new IdentityHashMap<>();
    /** Guarded may-use state per site, computed lazily by
     *  {@link #guardSetsByBlock} via a worklist (never a full rescan:
     *  the rescan form took minutes on TicTacToe+sys). */
    private final Map<PointsTo.Site,Map<CFGNode,Set<Set<Integer>>>> _guardedPerSite = new IdentityHashMap<>();
    private Map<CFGNode,Map<PointsTo.Site,Set<Set<Integer>>>> _guarded;

    public GuardedUsesRemaining(List<Node> all, List<CFGNode> cfg,
                   Map<CFGNode,List<CFGNode>> succ, Map<CFGNode,List<CFGNode>> pred,
                   Map<PointsTo.Site,Set<Node>> useNodes,
                   Map<PointsTo.Site,Set<CFGNode>> useBlocks,
                   Function<Node,CFGNode> cfgOf, Function<CFGNode,Boolean> inLoop) {
        _all = all; _cfg = cfg; _succ = succ; _pred = pred;
        _useNodes = useNodes; _cfgOf = cfgOf; _inLoop = inLoop;
        for( Node n : all ) _byNid.put(n._nid, n);
        // Loop Ifs, computed once per LoopNode (reverse-reachable from
        // the header, intersected with header-dominated): calling the
        // passed inLoop() per If would re-run a whole-CFG BFS per
        // (If, Loop) pair. idom() is safe here -- GuardedUsesRemaining is built on
        // the original graph, before any insertion splice.
        for( CFGNode l : _cfg ) {
            if( !(l instanceof LoopNode) || l instanceof StartNode ) continue;
            Set<CFGNode> rev = new HashSet<>();
            Deque<CFGNode> work = new ArrayDeque<>(List.of(l));
            while( !work.isEmpty() ) {
                CFGNode x = work.pop();
                if( !rev.add(x) ) continue;
                work.addAll(_pred.getOrDefault(x, List.of()));
            }
            for( CFGNode x : rev )
                if( x instanceof IfNode && dominatesViaIdom(l, x) ) _loopIfs.add(x._nid);
        }
        // The seed blocks are passed in (the analysis's own use-block
        // map), NOT derived from the use nodes: a Call's use lives at
        // the call AND at its CallEnd, and deriving blocks from the
        // Call node alone drops the CallEnd -- which made guarded
        // may-use disagree with plain may-use in both directions
        // (hundreds of phantom pruned/extra frontier edges).
        _useBlocks.putAll(useBlocks);
    }

    /** Does header L dominate c? Bounded idom walk (never Simple's
     *  domLCA -- a cyclic idom chain would spin there). */
    private static boolean dominatesViaIdom(CFGNode dom, CFGNode sub) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        CFGNode c = sub;
        while( c!=null ) {
            if( c==dom ) return true;
            if( !seen.add(c) ) return false;
            c = c.idom();
        }
        return false;
    }

    /** Is this If inside a loop (so its literals never contradict)? */
    public boolean isLoopIf(int ifNid) { return _loopIfs.contains(ifNid); }

    /** Use blocks for a site (from the use nodes). */
    public Set<CFGNode> useBlocks(PointsTo.Site site) {
        return _useBlocks.getOrDefault(site, Set.of());
    }

    // ---- statement order ---------------------------------------------

    /** Is this node a statement of its block (ordered, spliceable)? */
    private static boolean isStmt(Node n) {
        return n instanceof LoadNode || n instanceof StoreNode
            || n instanceof CallNode || n instanceof NewNode
            || n instanceof ReturnNode || n instanceof IfNode
            || n instanceof MemPhiNode || n instanceof PhiNode
            || n instanceof MemJoinNode || n instanceof ProjNode;
    }

    /** Statements of a block in dependency order (topological over
     *  intra-block def-use edges, _nid tiebreak). Cached. */
    public List<Node> stmtOrder(CFGNode head) {
        List<Node> cached = _stmtOrderCache.get(head);
        if( cached!=null ) return cached;
        List<Node> stmts = new ArrayList<>();
        Set<Node> inBlock = new HashSet<>();
        for( Node n : _all ) {
            if( !isStmt(n) ) continue;
            if( _cfgOf.apply(n)==head ) { stmts.add(n); inBlock.add(n); }
        }
        // Kahn: a statement is ready when all its intra-block inputs are placed.
        Map<Node,Integer> indeg = new HashMap<>();
        Map<Node,List<Node>> users = new HashMap<>();
        for( Node n : stmts ) {
            int d = 0;
            for( int i=0; i<n.nIns(); i++ ) {
                Node in = n.in(i);
                if( in!=null && inBlock.contains(in) ) {
                    d++;
                    users.computeIfAbsent(in, k -> new ArrayList<>()).add(n);
                }
            }
            indeg.put(n, d);
        }
        PriorityQueue<Node> ready = new PriorityQueue<>(Comparator.comparingInt(n -> n._nid));
        for( Node n : stmts ) if( indeg.get(n)==0 ) ready.add(n);
        List<Node> order = new ArrayList<>();
        while( !ready.isEmpty() ) {
            Node n = ready.poll();
            order.add(n);
            for( Node u : users.getOrDefault(n, List.of()) ) {
                int d = indeg.get(u)-1;
                indeg.put(u, d);
                if( d==0 ) ready.add(u);
            }
        }
        // Cyclic intra-block edges (a Phi and its backedge input live in
        // the same block only via the Region head) -- append leftovers
        // by _nid rather than dropping them.
        if( order.size() < stmts.size() ) {
            Set<Node> placed = new HashSet<>(order);
            List<Node> rest = new ArrayList<>();
            for( Node n : stmts ) if( !placed.contains(n) ) rest.add(n);
            rest.sort(Comparator.comparingInt(n -> n._nid));
            order.addAll(rest);
        }
        _stmtOrderCache.put(head, order);
        return order;
    }

    /** Index of a statement in its block's order, or -1. */
    public int stmtIndex(CFGNode head, Node stmt) {
        return stmtOrder(head).indexOf(stmt);
    }

    /** The mem value live just after a statement: a Store is itself the
     *  mem value; a Call/New's mem is its idx-1 Proj; a Load/Return's
     *  mem is its mem input; a Phi's mem is its Region's MemPhi output
     *  (the entry mem -- a Phi use happens at block entry). Null when
     *  no mem can be identified (caller must skip that position). */
    public Node memAfter(Node stmt) {
        if( stmt instanceof StoreNode ) return stmt;
        if( stmt instanceof CallNode call ) {
            CallEndNode cend = call.cend();
            if( cend!=null )
                for( Node o : cend._outputs )
                    if( o instanceof ProjNode p && p._idx==1 ) return p;
            return null;
        }
        if( stmt instanceof NewNode nnn ) {
            for( Node o : nnn._outputs )
                if( o instanceof ProjNode p && p._idx==1 ) return p;
            return null;
        }
        if( stmt instanceof PhiNode phi ) {
            Node r = phi.in(0);
            if( r instanceof RegionNode reg )
                for( Node o : new ArrayList<>(reg._outputs) )
                    if( o instanceof MemPhiNode ) return o;
            return null;
        }
        // Load / Return / If / MemJoin / Proj: mem is the mem input.
        if( stmt.nIns()>1 && stmt.in(1)!=null ) return stmt.in(1);
        return null;
    }

    /** Last use statement of a site in a block, in statement order. */
    public Node lastUseStatement(PointsTo.Site site, CFGNode head) {
        Set<Node> uses = _useNodes.get(site);
        if( uses==null ) return null;
        Node last = null;
        for( Node s : stmtOrder(head) )
            if( uses.contains(s) ) last = s;
        return last;
    }

    // ---- predicate-guarded may-use -----------------------------------

    /** Branch literal of edge c-&gt;s, or -1 when the edge carries none
     *  (only If -&gt; CProj edges carry a literal). */
    private int edgeLit(CFGNode c, CFGNode s) {
        if( s instanceof CProjNode p && p.in(0) instanceof IfNode iff )
            return lit(iff._nid, p._idx);
        return -1;
    }

    /** Is this guard satisfiable? Contradictory iff it holds both arms
     *  of a NON-loop If. Loop Ifs never contradict (re-execution). */
    public boolean satisfiable(Set<Integer> guard) {
        for( int l : guard ) {
            if( _loopIfs.contains(l >> 1) ) continue;
            if( guard.contains(l ^ 1) ) return false;
        }
        return true;
    }

    /** Insert a guard into a guard-set with subsumption + cap.
     *  Returns true iff the set changed. A guard that is a superset of
     *  an existing guard adds nothing; existing supersets are dropped.
     *  On overflow the set widens to top (the empty guard). */
    private static boolean addGuard(Set<Set<Integer>> set, Set<Integer> g0) {
        final Set<Integer> g = g0.size() > MAX_GUARD_LITS ? Set.of() : g0;
        for( Set<Integer> e : set )
            if( e.size() <= g.size() && g.containsAll(e) ) return false; // subsumed
        set.removeIf(e -> e.size() >= g.size() && e.containsAll(g));
        set.add(g);
        if( set.size() > MAX_GUARDS ) {
            // Widen: keep the weakest (smallest) guards; top subsumes all.
            List<Set<Integer>> sorted = new ArrayList<>(set);
            sorted.sort(Comparator.comparingInt(Set::size));
            set.clear();
            set.addAll(sorted.subList(0, MAX_GUARDS));
            for( Set<Integer> e : set )
                if( e.isEmpty() ) { set.clear(); set.add(Set.of()); break; }
        }
        return true;
    }

    /** Backward worklist for ONE site: state[c] = guard-sets under
     *  which a use of the site is reachable from c. Seeded with the
     *  empty guard at each use block; a changed block enqueues its
     *  predecessors only. Bounded: {@link #MAX_WORKLIST_STEPS}
     *  block-processings, after which the site widens to top (plain
     *  may-use -- pruning lost, never soundness). */
    public static final int MAX_WORKLIST_STEPS = 200_000;

    public Map<CFGNode,Set<Set<Integer>>> guardSetsByBlock(PointsTo.Site site) {
        Map<CFGNode,Set<Set<Integer>>> cached = _guardedPerSite.get(site);
        if( cached!=null ) return cached;
        Map<CFGNode,Set<Set<Integer>>> st = new IdentityHashMap<>();
        for( CFGNode c : _cfg ) st.put(c, new HashSet<>());
        Deque<CFGNode> work = new ArrayDeque<>();
        Set<CFGNode> useBlocks = _useBlocks.getOrDefault(site, Set.of());
        for( CFGNode u : useBlocks ) {
            if( addGuard(st.get(u), Set.of()) ) work.add(u);
        }
        int steps = 0;
        while( !work.isEmpty() ) {
            CFGNode s = work.pop();
            if( ++steps > MAX_WORKLIST_STEPS ) {
                // Widen to top on every block that can reach a use.
                Set<CFGNode> rev = new HashSet<>(useBlocks);
                Deque<CFGNode> rw = new ArrayDeque<>(useBlocks);
                while( !rw.isEmpty() ) {
                    CFGNode x = rw.pop();
                    for( CFGNode p : _pred.getOrDefault(x, List.of()) )
                        if( rev.add(p) ) rw.add(p);
                }
                for( CFGNode c : rev ) {
                    st.get(c).clear();
                    st.get(c).add(Set.of());
                }
                break;
            }
            for( CFGNode c : _pred.getOrDefault(s, List.of()) ) {
                int l = edgeLit(c, s);
                Set<Set<Integer>> tgt = st.get(c);
                boolean changed = false;
                for( Set<Integer> g : new ArrayList<>(st.get(s)) ) {
                    Set<Integer> g2;
                    if( l < 0 ) g2 = g;
                    else {
                        g2 = new HashSet<>(g);
                        g2.add(l);
                    }
                    if( addGuard(tgt, g2) ) changed = true;
                }
                if( changed ) work.add(c);
            }
        }
        _guardedPerSite.put(site, st);
        return st;
    }

    /** Guarded may-use, aggregated over sites (same shape as the old
     *  all-sites fixpoint, but built from the per-site worklists). */
    public Map<CFGNode,Map<PointsTo.Site,Set<Set<Integer>>>> guardedMay() {
        if( _guarded!=null ) return _guarded;
        Map<CFGNode,Map<PointsTo.Site,Set<Set<Integer>>>> st = new IdentityHashMap<>();
        for( CFGNode c : _cfg ) st.put(c, new IdentityHashMap<>());
        for( PointsTo.Site site : _useBlocks.keySet() ) {
            Map<CFGNode,Set<Set<Integer>>> per = guardSetsByBlock(site);
            for( CFGNode c : _cfg ) {
                Set<Set<Integer>> gs = per.get(c);
                if( gs!=null && !gs.isEmpty() ) st.get(c).put(site, gs);
            }
        }
        _guarded = st;
        return st;
    }

    /** Is there a satisfiable guard for this site at block c? */
    public boolean usesMayRemainUnderGuards(CFGNode c, PointsTo.Site site) {
        for( Set<Integer> g : guardSetsByBlock(site).getOrDefault(c, Set.of()) )
            if( satisfiable(g) ) return true;
        return false;
    }

    /** Sites with at least one satisfiable guard at block c: the
     *  guarded may-use set. A site whose every guard is contradictory
     *  (non-loop If taken both ways on every path) is NOT may-used here. */
    public Set<PointsTo.Site> usesMayRemainUnderGuards(CFGNode c) {
        Map<PointsTo.Site,Set<Set<Integer>>> m = guardedMay().get(c);
        if( m==null ) return Set.of();
        Set<PointsTo.Site> out = new HashSet<>();
        for( var e : m.entrySet() ) {
            for( Set<Integer> g : e.getValue() )
                if( satisfiable(g) ) { out.add(e.getKey()); break; }
        }
        return out;
    }

    /** Guarded frontier edges for a site ("from->to" / "from->end"):
     *  edges where guarded may-use goes true -&gt; false. Every
     *  may-false successor gets an edge (see FirstNonUseAnalysis.classifySites()'s note
     *  on the old break-out bug -- the same fix applies here). */
    public List<String> frontierUnderGuards(PointsTo.Site site) {
        List<String> frontier = new ArrayList<>();
        for( CFGNode c : _cfg ) {
            if( !usesMayRemainUnderGuards(c, site) ) continue;
            for( CFGNode s : _succ.getOrDefault(c, List.of()) ) {
                if( !usesMayRemainUnderGuards(s, site) ) frontier.add(c._nid + "->" + s._nid);
            }
            if( _succ.getOrDefault(c, List.of()).isEmpty() )
                frontier.add(c._nid + "->end");
        }
        return frontier;
    }

    /** Is there a guarded-reachable use of site from just after
     *  statement U in block B? Checks later statements in B, then the
     *  guarded may-use at B's successors. (Loop backedges make the
     *  successor check true for loop-carried uses, so this correctly
     *  refuses a mid-block free there.) */
    public boolean usesRemainAfterStatement(PointsTo.Site site, CFGNode head, Node u) {
        Set<Node> uses = _useNodes.get(site);
        if( uses!=null ) {
            List<Node> order = stmtOrder(head);
            int idx = order.indexOf(u);
            if( idx >= 0 )
                for( int i = idx+1; i < order.size(); i++ )
                    if( uses.contains(order.get(i)) ) return true;
        }
        for( CFGNode s : _succ.getOrDefault(head, List.of()) )
            if( usesMayRemainUnderGuards(s).contains(site) ) return true;
        return false;
    }
}
