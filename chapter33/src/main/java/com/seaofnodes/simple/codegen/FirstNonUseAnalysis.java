package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.Eval2;
import com.seaofnodes.simple.node.*;
import com.seaofnodes.simple.type.*;
import java.nio.file.*;
import java.util.*;

/** CPAchecker-style destructor analysis as a native chapter33 phase.
 *
 *  Theory role: computes uses-remaining per allocation site and
 *  classifies each site into the positive set -- stack, region,
 *  heap+free, or a named exit (RETAINED / UNSUPPORTED).  The
 *  frontier it reports is the first point of non-use: the edges
 *  where uses-remaining reaches zero on every continuation.
 *  Decides only; FreeInsertion places the frees.
 *
 *  Reimplements, in Java, the core of the Python prototypes
 *  {@code alias_cpa.py} and {@code stack_region.py} (Stroscot repo,
 *  docs/knowledge/prototype/), operating directly on the Sea of Nodes
 *  graph and on PointsTo's facts.  No Python, no JSON bridge.
 *
 *  Analysis, per allocation site (one NewNode):
 *  <ul>
 *  <li>Points-to: REUSED from PointsTo ({@code P} per node, {@code H}
 *      per (Site,field)).  Not rebuilt from scratch.</li>
 *  <li>May-use: backward reachability over the CFG (Region/If/Loop/
 *      Return/Start/Stop): a site may be used at a CFG node iff some
 *      use of it is reachable from that node.  The free frontier is
 *      the set of CFG edges where may-use goes true -&gt; false.</li>
 *  <li>Field flow: a forward dataflow over the main function that
 *      tracks, per (Site,field), which Sites the field may hold at
 *      each CFG node, starting from PointsTo's flow-insensitive
 *      {@code H} as top.  A Store whose base points to exactly one
 *      known Site STRONG-updates that field (the old value is
 *      forgotten on that path); otherwise it weak-updates (union).
 *      This is the precision PointsTo lacks: a may-points-to set
 *      "cannot by itself prove that an overwrite removed the last
 *      usable reference".  A strong update does NOT require a
 *      unique pointer -- it requires establishing WHICH concrete
 *      storage cell is overwritten (recency: one abstract Site may
 *      still denote many concrete objects, so a loop Site never
 *      strong-updates).</li>
 *  <li>Free decision: free a site iff (a) no may-use remains after
 *      the frontier AND (b) no LIVE alias can reach its storage --
 *      the liveness proof, not a no-aliases check.  A dead local
 *      holding the old pointer does not block a free.</li>
 *  <li>Escape / storage decision; kinds defined by this pass
 *      (carried over from the ch33_wip memory-management.md §4 list):
 *      FIXED_SLOT (known size, single object, frame lifetime),
 *      CALLER_REGION (returned from a factory),
 *      ITERATION_REGION (loop site whose old objects die each
 *      iteration), OPEN_TIP (growing array at a stack tip),
 *      HEAP (escapes, or old objects used after the loop exit),
 *      FREE_AT_DEL (explicit user {@code .del()}),
 *      RETAINED (escapes to a retention boundary -- an unknown/
 *      native/summary/recursive call, a raw pointer, or a static
 *      field not confined to the entry function -- whose future
 *      uses no frontier in this program can see; no free is
 *      inserted, because freeing would speculate that the other
 *      side does not retain),
 *      UNSUPPORTED (analysis cannot prove a lifetime -- error).</li>
 *  </ul>
 *
 *  Retention (RETAINED) is decided before escape: an escaping site
 *  whose only escapes are to known code (a parameter holder, a
 *  factory return) still has a visible death frontier in its
 *  callers, so HEAP + free is a proof, not a speculation.  A site
 *  reachable from a retained root has no such frontier: the
 *  retaining side may use it at times this program's CFG does not
 *  contain.  That is Cliff Click's RETAINED/INCOMPLETE verdict in
 *  AllocationChoicesTest.NativeRetentionAndUnresolvedEffects and
 *  AllocationSignaturesTest.UnknownAndRecursionAreBoundaries, and
 *  the static-saved Box in StaticObjectsAreNotFreshPerCall; this
 *  pass consumes AllocationChoices' RETAINED reason for the call
 *  boundary (re-deriving signature retain propagation here would
 *  only be a second, worse copy of it) and adds its own scan for
 *  the static boundary, which AllocationChoices merges into
 *  INPUT_OR_STATIC with the parameter case this pass can handle.
 *
 *  Honest limits of this first version (see real-simple/README.md):
 *  field flow runs only in the main function; reads inside a callee
 *  are attributed to the call site using the caller's field state.
 *  No Free node is inserted yet -- this phase DECIDES, it does not
 *  rewrite the graph.  Recency (MR vs OLD) is approximated by
 *  "loop site" + "uses outside the loop".
 */
public final class FirstNonUseAnalysis {

    public static final class SiteDecision {
        public final Node site;          // the NewNode
        public final String type, kind, region, reason;
        public final List<String> frontier; // "fromNid->toNid" CFG edges
        /** Predicate-guarded frontier (same format): edges where
         *  GUARDED may-use goes true -&gt; false. Subset of
         *  {@link #frontier} in the common case; edges pruned here are
         *  ones whose only remaining uses sit behind a branch outcome
         *  that already failed on the path to the edge. Set by classifySites()
         *  after classifySiteStrategy() returns. */
        public List<String> frontierUnderGuards = List.of();
        public final int uses;
        public SiteDecision(Node site, String type, String kind, String region,
                        String reason, List<String> frontier, int uses) {
            this.site=site; this.type=type; this.kind=kind; this.region=region;
            this.reason=reason; this.frontier=frontier; this.uses=uses;
        }
        @Override public String toString() {
            return String.format("%-14s %-16s %-16s %-12s uses=%-3d frontier=%s | %s",
                "new#"+site._nid, type, kind, region==null?"-":region, uses, frontier, reason);
        }
    }

    private final CodeGen _code;
    private final PointsTo _pts;

    // ---- instrumentation (CPA_STATS=1) ---------------------------------
    // Counts for the state-explosion diagnosis: the Java phase is a
    // dataflow fixpoint, not an explicit-state worklist, so the
    // analogues of "abstract states / worklist iterations" are the
    // fixpoint passes and the lattice size (|main CFG| x |FKey|).
    static final class Stats {
        static long tCollect, tBuildCFG, tFieldFlow, tUses, tDecide, tGuarded;
        static int nAll, nCfg, nMain, nSites, nStores, nLoops, nFKeys;
        static int ffIters, ffTransfers;      // field-flow fixpoint passes, transfer() calls
        static long ffTransferNs;             // time inside transfer()
        static int inLoopCalls, siteInLoopCalls;
        static int mayIters;                  // may-use fixpoint passes
        static int guardedIters, guardedPrunedEdges, guardedExtraEdges; // guarded may-use fixpoint passes, frontier edges pruned vs plain, guarded edges not in plain (tripwire: must be 0)
        static int decideScans;               // classifySiteStrategy/escapeReason full _all scans
        static boolean on() { return System.getenv("CPA_STATS")!=null; }
        static void print() {
            if( !on() ) return;
            System.err.println("CPA_STATS nodes=" + nAll + " cfg=" + nCfg + " mainCFG=" + nMain
                + " sites=" + nSites + " stores=" + nStores + " loops=" + nLoops + " fkeys=" + nFKeys
                + " latticeStates=" + ((long)nMain*nFKeys));
            System.err.println("CPA_STATS ms collect=" + tCollect + " buildCFG=" + tBuildCFG
                + " fieldFlow=" + tFieldFlow + " computeUses=" + tUses + " decide=" + tDecide);
            System.err.println("CPA_STATS fieldFlow iters=" + ffIters + " transfers=" + ffTransfers
                + " transferMs=" + (ffTransferNs/1_000_000)
                + " inLoopCalls=" + inLoopCalls + " siteInLoopCalls=" + siteInLoopCalls);
            System.err.println("CPA_STATS mayUse iters=" + mayIters + " guardedIters=" + guardedIters
                + " guardedPrunedEdges=" + guardedPrunedEdges + " guardedExtraEdges=" + guardedExtraEdges
                + " guardedMs=" + tGuarded + " decideFullScans=" + decideScans);
        }
    }

    // Results of the last analyze(), for the insertion pass and its checker.
    private List<SiteDecision> _decisions;
    private Map<CFGNode,Set<PointsTo.Site>> _may;
    /** Statement-level positions + predicate-guarded may-use (GuardedUsesRemaining). */
    private GuardedUsesRemaining _guardedUses;
    private Map<CFGNode,Set<PointsTo.Site>> _guardedMay;

    /** Run the analysis and keep it, so the insertion pass can reuse the may-use map. */
    public static FirstNonUseAnalysis analyze(CodeGen code) {
        FirstNonUseAnalysis c = new FirstNonUseAnalysis(code);
        c.analyze();
        return c;
    }
    /** Decisions from the last analyze(). */
    public List<SiteDecision> decisions() { return _decisions; }
    /** May-use map from the last analyze(): CFG node -> sites that may still be used from there. */
    public Map<CFGNode,Set<PointsTo.Site>> usesMayRemainByBlock() { return _may; }
    /** Field-flow-filtered uses from the last analyze(): site -> CFG nodes where it may be used. */
    public Map<PointsTo.Site,Set<CFGNode>> uses() { return _uses; }
    /** Use NODES from the last analyze(): site -> data nodes that use it
     *  (Load/Store/Call/Return/Phi/...). Statement-level positions are
     *  computed from these. */
    public Map<PointsTo.Site,Set<Node>> useNodes() { return _useNodes; }
    /** Statement-level helper (positions, mem-after, guarded may-use). */
    public GuardedUsesRemaining guardedUsesRemaining() { return _guardedUses; }
    /** Guarded may-use map: CFG node -> sites with a satisfiable guard there. */
    public Map<CFGNode,Set<PointsTo.Site>> usesMayRemainUnderGuardsByBlock() { return _guardedMay; }

    // All nodes, CFG nodes, CFG successors/predecessors
    private final List<Node> _all = new ArrayList<>();
    private final List<CFGNode> _cfg = new ArrayList<>();
    private final Map<CFGNode,List<CFGNode>> _succ = new IdentityHashMap<>();
    private final Map<CFGNode,List<CFGNode>> _pred = new IdentityHashMap<>();

    // Field-flow state: per CFG node, (Site,field) -> sites (+unknown)
    private record FKey(PointsTo.Site site, String field) {}
    private static final class FVal {
        final Set<PointsTo.Site> sites = new HashSet<>();
        boolean unknown;
        FVal copy() { FVal v=new FVal(); v.sites.addAll(sites); v.unknown=unknown; return v; }
        @Override public boolean equals(Object o) {
            return o instanceof FVal v && sites.equals(v.sites) && unknown==v.unknown;
        }
        @Override public int hashCode() { return sites.hashCode()*31+Boolean.hashCode(unknown); }
    }
    private final Map<CFGNode,Map<FKey,FVal>> _fieldIn = new IdentityHashMap<>();
    private final Map<CFGNode,Map<FKey,FVal>> _fieldOut = new IdentityHashMap<>();

    // Retention: NewNode site -> why it must not be freed (see
    // computeRetention).  Absent means no retention boundary found.
    private final Map<NewNode,String> _retained = new IdentityHashMap<>();

    // Uses: site -> CFG nodes where it may be used (after field-flow filtering)
    private final Map<PointsTo.Site,Set<CFGNode>> _uses = new IdentityHashMap<>();
    // Uses: site -> data nodes that use it (statement positions)
    private final Map<PointsTo.Site,Set<Node>> _useNodes = new IdentityHashMap<>();
    private final Map<PointsTo.Site,Integer> _useCount = new IdentityHashMap<>();

    private FirstNonUseAnalysis(CodeGen code) { _code=code; _pts=code._allocation._pointsTo; }

    public static List<SiteDecision> run(CodeGen code) {
        return new FirstNonUseAnalysis(code).analyze();
    }

    // ---------------------------------------------------------------
    private List<SiteDecision> analyze() {
        long t0 = System.currentTimeMillis();
        collect();
        Stats.tCollect = System.currentTimeMillis()-t0; Stats.nAll = _all.size(); Stats.nCfg = _cfg.size();
        t0 = System.currentTimeMillis();
        buildCFG();
        Stats.tBuildCFG = System.currentTimeMillis()-t0;
        computeRetention();
        t0 = System.currentTimeMillis();
        fieldFlow();
        Stats.tFieldFlow = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        computeUsesRemaining();
        Stats.tUses = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        _guardedUses = new GuardedUsesRemaining(_all, _cfg, _succ, _pred, _useNodes, _uses, this::cfgOf, this::inLoop);
        _guardedUses.guardedMay(); // force the guarded fixpoint now (timed here)
        _guardedMay = new IdentityHashMap<>();
        for( CFGNode c : _cfg ) _guardedMay.put(c, _guardedUses.usesMayRemainUnderGuards(c));
        Stats.tGuarded = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        _decisions = classifySites();
        Stats.tDecide = System.currentTimeMillis()-t0;
        Stats.print();
        return _decisions;
    }

    private void collect() {
        _code._start.walk(n -> { _all.add(n); if( n instanceof CFGNode c ) _cfg.add(c); return null; });
    }

    private void buildCFG() {
        for( CFGNode c : _cfg ) { _succ.put(c,new ArrayList<>()); _pred.put(c,new ArrayList<>()); }
        for( CFGNode c : _cfg ) {
            if( c instanceof StopNode || c instanceof StopCUNode ) continue; // terminal
            for( int i=0; i<c.nOuts(); i++ ) {
                Node o = c.out(i);
                if( !(o instanceof CFGNode s) || !_succ.containsKey(s) ) continue;
                if( s instanceof XCtrlNode ) continue;      // dead control, not a successor
                if( s == _code._start ) continue;           // keep edge back to Start, not control flow
                                                            // (StartCUNode extends StartNode, so test identity, not type)
                if( s instanceof FunNode ) continue;        // callee entry, not a successor of the call
                if( s.fun()!=null && s.fun().summary()!=null ) continue; // summary wrapper
                if( c.fun()!=null && c.fun().summary()!=null ) continue;
                _succ.get(c).add(s);
                _pred.get(s).add(c);
            }
        }
    }

    // Block head controlling a CFG node (Start/Region/CProj/CallEnd are
    // heads; If/Return/Call are tails of the block headed by cfg(0)).
    private CFGNode headOf(CFGNode c) {
        while( c!=null && !c.blockHead() ) {
            CFGNode p = c.nIns()>0 ? c.cfg(0) : null;
            if( p==null || p==c ) break;
            c = p;
        }
        return c;
    }

    // CFG node controlling a node: itself if a CFGNode, else its ctrl input,
    // else the first CFGNode found by walking data inputs; always reduced
    // to the block head.
    private CFGNode cfgOf(Node n) {
        Set<Node> seen = new HashSet<>();
        Deque<Node> work = new ArrayDeque<>(List.of(n));
        while( !work.isEmpty() ) {
            Node x = work.pop();
            if( !seen.add(x) ) continue;
            if( x instanceof CFGNode c ) return headOf(c);
            if( x.nIns()>0 && x.in(0) instanceof CFGNode c ) return headOf(c);
            for( int i=0; i<x.nIns(); i++ )
                if( x.in(i)!=null ) work.push(x.in(i));
        }
        return null;
    }

    private boolean inMainFun(Node n) {
        CFGNode c = cfgOf(n);
        if( c==null ) return false;
        FunNode f = c.fun();
        return f!=null && f.in(1) instanceof StartNode;
    }

    private boolean inLoop(CFGNode c) {
        Stats.inLoopCalls++;
        // A CFG node is inside loop L iff L dominates it AND it can reach
        // L again (it lies on a cycle through L).  Dominance alone is not
        // enough: the region after a loop is dominated by the loop header
        // but cannot reach it, so it is outside.  Uses Simple's own
        // idom-chain dominates(), not a rebuilt dominator set.
        for( CFGNode l : _cfg ) {
            if( !(l instanceof LoopNode) || l instanceof StartNode ) continue;
            if( l.dominates(c, null) && reaches(c, l) ) return true;
        }
        return false;
    }

    private boolean reaches(CFGNode from, CFGNode to) {
        Set<CFGNode> seen = new HashSet<>();
        Deque<CFGNode> work = new ArrayDeque<>(List.of(from));
        while( !work.isEmpty() ) {
            CFGNode x = work.pop();
            if( x==to ) return true;
            if( !seen.add(x) ) continue;
            work.addAll(_succ.getOrDefault(x, List.of()));
        }
        return false;
    }

    // ---------------------------------------------------------------
    // Field flow: forward dataflow over main-fun CFG nodes only.
    // State: (Site,field) -> sites.  Start from PointsTo's H (top).
    private Map<FKey,FVal> topState() {
        Map<FKey,FVal> st = new HashMap<>();
        for( PointsTo.Site s : _pts._sites.values() ) {
            if( s._byFld==null ) continue;
            for( int fx=0; fx<s._byFld.length; fx++ ) {
                PointsTo.Points p = s._byFld[fx];
                if( p==null ) continue;
                FVal v = new FVal();
                v.sites.addAll(p._sites); v.unknown = p._unknown;
                st.put(new FKey(s, s.type()._fields[fx]._fname), v);
            }
        }
        return st;
    }

    private Map<FKey,FVal> mergeStates(List<Map<FKey,FVal>> ins) {
        Map<FKey,FVal> out = new HashMap<>();
        for( Map<FKey,FVal> in : ins )
            for( var e : in.entrySet() ) {
                FVal v = out.computeIfAbsent(e.getKey(), k -> new FVal());
                v.sites.addAll(e.getValue().sites);
                v.unknown |= e.getValue().unknown;
            }
        return out;
    }

    private void fieldFlow() {
        List<CFGNode> main = _cfg.stream().filter(c -> {
            FunNode f = c.fun();
            return f!=null && f.in(1) instanceof StartNode;
        }).toList();
        Stats.nMain = main.size();
        Stats.nSites = _pts._sites.size();
        Stats.nStores = (int)_all.stream().filter(n -> n instanceof StoreNode).count();
        Stats.nLoops = (int)_cfg.stream().filter(c -> c instanceof LoopNode && !(c instanceof StartNode)).count();
        Map<FKey,FVal> top = topState();
        Stats.nFKeys = top.size();
        for( CFGNode c : main ) { _fieldIn.put(c, topState()); _fieldOut.put(c, topState()); }
        // Greatest fixpoint from top: iterate until stable.
        boolean changed = true;
        while( changed ) {
            Stats.ffIters++;
            changed = false;
            for( CFGNode c : main ) {
                List<Map<FKey,FVal>> ins = new ArrayList<>();
                for( CFGNode p : _pred.get(c) )
                    if( _fieldOut.containsKey(p) ) ins.add(_fieldOut.get(p));
                Map<FKey,FVal> in = ins.isEmpty() ? topState() : mergeStates(ins);
                long tt = System.nanoTime();
                Map<FKey,FVal> out = transfer(c, in);
                Stats.ffTransferNs += System.nanoTime()-tt;
                Stats.ffTransfers++;
                if( !in.equals(_fieldIn.get(c)) || !out.equals(_fieldOut.get(c)) ) {
                    _fieldIn.put(c,in); _fieldOut.put(c,out); changed = true;
                }
            }
        }
    }

    // Apply the Stores controlled by CFG node c to a copy of `in`.
    private Map<FKey,FVal> transfer(CFGNode c, Map<FKey,FVal> in) {
        Map<FKey,FVal> out = new HashMap<>();
        for( var e : in.entrySet() ) out.put(e.getKey(), e.getValue().copy());
        for( Node n : _all ) {
            if( !(n instanceof StoreNode st) || cfgOf(st)!=c ) continue;
            PointsTo.Points bases = _pts.getPts(st.ptr());
            PointsTo.Points vals  = _pts.getPts(st.val());
            if( bases==null || vals==null ) continue;
            if( System.getenv("CPA_DEBUG")!=null )
                System.err.println("store #" + st._nid + " " + st._name + " at cfg#" + c._nid
                    + " bases=" + bases._sites.size() + " unknown=" + bases._unknown
                    + " vals=" + vals._sites.size());
            String field = st._name;
            if( bases._sites.size()==1 && !bases._unknown ) {
                // Strong update: this store definitely overwrites the cell.
                // (Recency guard: a loop Site denotes many concrete objects,
                // so a store through a loop Site never strong-updates.)
                PointsTo.Site base = bases._sites.iterator().next();
                if( !siteInLoop(base) ) {
                    FVal v = new FVal();
                    v.sites.addAll(vals._sites); v.unknown = vals._unknown;
                    out.put(new FKey(base, field), v);
                    continue;
                }
            }
            // Weak update: retain old + new possibilities.
            for( PointsTo.Site base : bases._sites ) {
                FVal v = out.computeIfAbsent(new FKey(base, field), k -> new FVal());
                v.sites.addAll(vals._sites);
                v.unknown |= vals._unknown;
            }
            if( bases._unknown ) {
                // Unknown base: every site's field of this name may change.
                for( var e : out.entrySet() )
                    if( e.getKey().field().equals(field) ) {
                        e.getValue().sites.addAll(vals._sites);
                        e.getValue().unknown |= vals._unknown;
                    }
            }
        }
        return out;
    }

    private boolean siteInLoop(PointsTo.Site s) {
        Stats.siteInLoopCalls++;
        return s._node instanceof NewNode nnn && inLoop(cfgOf(nnn));
    }

    // Flow-sensitive field value at a CFG node, for (site,field).
    private FVal fieldAt(CFGNode c, PointsTo.Site s, String field) {
        Map<FKey,FVal> st = _fieldIn.get(c);
        if( st==null ) return null;
        return st.get(new FKey(s, field));
    }

    // ---------------------------------------------------------------
    private void addUse(PointsTo.Site s, CFGNode at, Node useNode) {
        if( at==null ) return;
        _uses.computeIfAbsent(s, k -> new HashSet<>()).add(at);
        if( useNode!=null ) _useNodes.computeIfAbsent(s, k -> new HashSet<>()).add(useNode);
        _useCount.merge(s, 1, Integer::sum);
    }

    private void computeUsesRemaining() {
        // Direct uses from PointsTo points-to (SSA locals are
        // flow-sensitive by construction), plus field loads filtered
        // through the flow-sensitive field state.
        for( Node n : _all ) {
            CFGNode at = cfgOf(n);
            if( n instanceof StoreNode st ) {
                // A store uses its base and its stored value.
                usePts(st.ptr(), at, st);
                usePts(st.val(), at, st);
                continue;
            }
            if( n instanceof ReturnNode ret ) {
                usePts(ret.expr(), at, ret);
                continue;
            }
            if( n instanceof CallNode call ) {
                // A call uses its pointer arguments at the call AND the
                // use stays live through the CallEnd: the call executes as
                // part of its block, but the callee reads the argument
                // during the call, so the frontier must land AFTER the
                // CallEnd. Attributing the use only to the block head put
                // the frontier on the (block head -> call) edge, i.e. a
                // free BEFORE the call -- a use-after-free.
                CallEndNode cend = call.cend();
                for( int i=0; i<call.nIns(); i++ ) {
                    Node a = call.in(i);
                    if( a!=null && a._type instanceof TypeMemPtr ) {
                        usePts(a, at, call);
                        if( cend!=null ) usePts(a, cend, call);
                    }
                }
                continue;
            }
            if( n instanceof LoadNode load ) {
                // Field load: base is used; the loaded value is the
                // flow-sensitive field content at this point.
                usePts(load.ptr(), at, load);
                if( at!=null ) {
                    PointsTo.Points bases = _pts.getPts(load.ptr());
                    if( bases!=null )
                        for( PointsTo.Site base : bases._sites ) {
                            FVal v = fieldAt(at, base, load._name);
                            if( v!=null )
                                for( PointsTo.Site s : v.sites ) addUse(s, at, load);
                        }
                }
                continue;
            }
            if( n instanceof PhiNode ) {
                // Phi inputs are uses at the phi's region.
                for( int i=1; i<n.nIns(); i++ ) usePts(n.in(i), at, n);
                continue;
            }
            // Generic: a node whose points-to mentions a site uses it,
            // except the definition itself (Proj of a NewNode) and
            // non-main-function bodies (attributed to call sites instead).
            if( n instanceof ProjNode p && p.in(0) instanceof NewNode ) continue;
            if( !inMainFun(n) && !(n instanceof CFGNode) ) continue;
            PointsTo.Points p = _pts.getPts(n);
            if( p!=null ) for( PointsTo.Site s : p._sites ) addUse(s, at, n);
        }
        // Callee field reads attributed to call sites: a call whose
        // reference argument's sites have fields reads those fields
        // (with the caller's flow-sensitive values) inside the callee.
        for( Node n : _all ) {
            if( !(n instanceof CallNode call) ) continue;
            CFGNode at = cfgOf(call);
            if( at==null || !inMainFun(call) ) continue;
            CallEndNode cend = call.cend();
            for( int i=0; i<call.nIns(); i++ ) {
                Node a = call.in(i);
                if( a==null || !(a._type instanceof TypeMemPtr) ) continue;
                PointsTo.Points pts = _pts.getPts(a);
                if( pts==null ) continue;
                for( PointsTo.Site s : pts._sites ) {
                    if( s._byFld==null ) continue;
                    for( int fx=0; fx<s._byFld.length; fx++ ) {
                        String fname = s.type()._fields[fx]._fname;
                        FVal v = fieldAt(at, s, fname);
                        if( v!=null ) for( PointsTo.Site t : v.sites ) {
                            addUse(t, at, call);
                            if( cend!=null ) addUse(t, cend, call);
                        }
                    }
                }
            }
        }
    }

    private void usePts(Node n, CFGNode at, Node useNode) {
        if( n==null || at==null ) return;
        PointsTo.Points p = _pts.getPts(n);
        if( p!=null ) for( PointsTo.Site s : p._sites ) addUse(s, at, useNode);
    }

    // ---------------------------------------------------------------
    private List<SiteDecision> classifySites() {
        // May-use: backward fixpoint over the CFG.
        Map<CFGNode,Set<PointsTo.Site>> may = new IdentityHashMap<>();
        for( CFGNode c : _cfg ) may.put(c, new HashSet<>());
        for( var e : _uses.entrySet() )
            for( CFGNode c : e.getValue() ) may.get(c).add(e.getKey());
        boolean changed = true;
        while( changed ) {
            Stats.mayIters++;
            changed = false;
            for( CFGNode c : _cfg )
                for( CFGNode s : _succ.get(c) )
                    if( may.get(c).addAll(may.get(s)) ) changed = true;
        }
        _may = may;

        List<SiteDecision> out = new ArrayList<>();
        for( PointsTo.Site site : _pts._sites.values() ) {
            if( !(site._node instanceof NewNode nnn) ) continue;
            // Skip the retained constructor body: the executed allocation
            // is the inlined copy in the caller (cf. Chapter33Test.sites2).
            CFGNode sc = cfgOf(nnn);
            if( sc!=null && sc.fun()!=null && sc.fun()._name.endsWith(".<new>") ) {
                System.out.println("note: skipping retained constructor-body site new#"
                    + nnn._nid + " in " + sc.fun()._name + " (inlined copy decides)");
                continue;
            }
            String type = nnn._ts.str(); // try2: NewNode has no _deletable; .del()/[^] were removed
            // Frontier edges: may-use true here, false at the successor.
            // NOTE: every may-false successor gets an edge. An earlier
            // form broke out of the successor loop at the first may-true
            // successor, which silently dropped genuine frontier edges
            // that happened to follow a live successor in _succ order
            // (the list was order-dependent and incomplete -- the
            // guarded frontier exposed this: 306 edges were missing).
            // A free on edge c->s1 executes only on paths taking s1,
            // where no use remains; paths taking a live successor s2
            // are unaffected. So all may-false successors are frontier.
            List<String> frontier = new ArrayList<>();
            for( CFGNode c : _cfg ) {
                if( !may.get(c).contains(site) ) continue;
                for( CFGNode s : _succ.get(c) ) {
                    if( !may.get(s).contains(site) ) frontier.add(c._nid + "->" + s._nid);
                }
                if( _succ.get(c).isEmpty() ) frontier.add(c._nid + "->end");
            }
            int uses = _useCount.getOrDefault(site, 0);
            SiteDecision dd = classifySiteStrategy(site, nnn, type, frontier, uses, may);
            // Predicate-guarded frontier, from the statement-level
            // analysis: same edges minus ones whose only remaining uses
            // sit behind a failed branch outcome. Kind/reason/uses are
            // untouched -- only the frontier (the placement input) moves.
            dd.frontierUnderGuards = _guardedUses.frontierUnderGuards(site);
            Set<String> plain = new HashSet<>(frontier);
            Set<String> guarded = new HashSet<>(dd.frontierUnderGuards);
            for( String e : plain ) if( !guarded.contains(e) ) Stats.guardedPrunedEdges++;
            for( String e : guarded ) if( !plain.contains(e) ) Stats.guardedExtraEdges++;
            out.add(dd);
        }
        out.sort(Comparator.comparingInt(d -> d.site._nid));
        return out;
    }

    // try2 has no Intrinsic.arrayDelete (the old deletion machinery,
    // including .del(), was removed). Replicate its old test inline so
    // the FREE_AT_DEL branch still works if .del() ever returns; on
    // try2 as it stands this is dead code -- no call can match.
    private static boolean isArrayDelete(CallNode call) {
        return call.fptr()._type instanceof TypeFunPtr fp && fp.isConstant() &&
            "simple_array_delete".equals(CodeGen.CODE.externFunc(fp.fidx()));
    }

    // ---------------------------------------------------------------
    // Retention boundaries: sites that must not be freed on
    // speculation.  Two channels, matching Cliff's semantics:
    //
    // (1) Call boundary.  AllocationChoices' RETAINED reason means
    //     the site is reachable from an explicitly retained pointer
    //     in its allocating function's signature: it was passed
    //     (directly, or inside a holder) to an unknown / native /
    //     summary / recursive call, or turned into a raw pointer.
    //     The other side may keep it indefinitely, so the visible
    //     frontier after the call proves nothing.  INCOMPLETE alone
    //     does NOT retain: it only says the allocating function has
    //     some unresolved boundary, and if this site is not reachable
    //     from that boundary's retained roots, the boundary never
    //     received it (class-init boundaries make many innocent
    //     functions INCOMPLETE).  INPUT_OR_STATIC alone does not
    //     retain either: a parameter holder has an owner frame whose
    //     frontier this pass can see (the grow-buffer case), which
    //     is exactly the HEAP + caller-frontier proof.  NO_SIGNATURE
    //     retains, because without a signature non-retention is
    //     unprovable and the honest exit is to say so.
    //
    // (2) Static boundary.  A site stored (directly, or inside a
    //     holder) into a static field is retained UNLESS every
    //     access to that field is confined to one entry function
    //     (main / <clinit>, executed once).  The exception exists
    //     because a top-level val/var in Simple IS a class static:
    //     loopcell's head, phiuse's b and factory's first/second are
    //     statics in name, but with all accesses in the entry
    //     function the frontier proof covers every load, so the
    //     static is a named local for lifetime purposes.  Once a
    //     helper function stores or loads the field (the
    //     StaticObjectsAreNotFreshPerCall save/get pair), the field
    //     outlives any frame and future calls are entry points this
    //     CFG does not contain, so no frontier can prove death.
    private void computeRetention() {
        // (1) Call boundary, from Cliff's choices.  Signatures are
        // only defined at Phase.Allocation (their constructor
        // asserts it); the driver always runs this pass there.  At
        // any other phase the static scan below still runs, but the
        // call boundary is unchecked -- callers must not do that.
        if( _code._phase==CodeGen.Phase.Allocation ) {
            for( AllocationChoices.Choice c : _code._allocation.choices()._order ) {
                if( c._reasons.contains(AllocationChoices.Reason.RETAINED) )
                    _retained.put(c._allocation,
                        "reachable from an explicitly retained pointer (AllocationChoices "
                        + c._reasons + "): passed to an unknown/native/summary/recursive call "
                        + "(or a raw pointer) that may retain it beyond any frontier in this "
                        + "program; no free inserted");
                else if( c._reasons.contains(AllocationChoices.Reason.NO_SIGNATURE) )
                    _retained.put(c._allocation,
                        "no allocation signature for this site (AllocationChoices "
                        + c._reasons + "); non-retention is unprovable, so no free inserted");
            }
        }
        // (2) Static boundary, from a direct scan: AllocationChoices
        // merges static with parameter roots (INPUT_OR_STATIC), and
        // only the static half is a retention boundary here.
        // A static access is a Store/Load whose base points to a
        // constant (pre-allocated) site; a static store holds its
        // value's sites plus everything reachable through their
        // fields (a holder stored into a static retains its contents).
        record Access(Node node, Set<PointsTo.Site> bases, String field) {}
        List<Access> accesses = new ArrayList<>();
        Map<PointsTo.Site,List<Access>> heldBy = new IdentityHashMap<>();
        for( Node n : _all ) {
            Node ptr; String field; Node val = null;
            if( n instanceof StoreNode st ) { ptr = st.ptr(); field = st._name; val = st.val(); }
            else if( n instanceof LoadNode ld ) { ptr = ld.ptr(); field = ld._name; }
            else continue;
            PointsTo.Points bases = _pts.getPts(ptr);
            if( bases==null ) continue;
            Set<PointsTo.Site> constBases = new HashSet<>();
            for( PointsTo.Site b : bases._sites )
                if( b._node instanceof ConstantNode ) constBases.add(b);
            if( constBases.isEmpty() ) continue;
            Access acc = new Access(n, constBases, field);
            accesses.add(acc);
            if( val==null ) continue;
            PointsTo.Points vals = _pts.getPts(val);
            if( vals==null ) continue;
            Set<PointsTo.Site> held = new HashSet<>();
            Deque<PointsTo.Site> work = new ArrayDeque<>(vals._sites);
            while( !work.isEmpty() ) {
                PointsTo.Site s = work.pop();
                if( !held.add(s) || s._byFld==null ) continue;
                for( PointsTo.Points p : s._byFld )
                    if( p!=null ) work.addAll(p._sites);
            }
            for( PointsTo.Site s : held )
                if( s._node instanceof NewNode )
                    heldBy.computeIfAbsent(s, k -> new ArrayList<>()).add(acc);
        }
        for( var e : heldBy.entrySet() ) {
            if( !(e.getKey()._node instanceof NewNode nnn) || _retained.containsKey(nnn) ) continue;
            // Every access to every static field that may hold this
            // site, in one entry function?  Then the frontier proof
            // covers all loads and the static is entry-confined.
            Set<FunNode> accessFuns = new HashSet<>();
            Set<String> fields = new TreeSet<>();
            for( Access store : e.getValue() ) {
                fields.add(store.field());
                for( Access acc : accesses )
                    if( acc.field().equals(store.field())
                        && !Collections.disjoint(acc.bases(), store.bases()) )
                        // accessFun only for accesses to a field that
                        // may hold a site: on TicTacToe/sys no static
                        // store holds a site, so the forward walk in
                        // accessFun never runs there at all.
                        accessFuns.add(accessFun(acc.node()));
            }
            boolean confined = accessFuns.size()==1
                && accessFuns.iterator().next()!=null
                && accessFuns.iterator().next().in(1) instanceof StartNode;
            if( !confined ) {
                Set<String> funNames = new TreeSet<>();
                for( FunNode f : accessFuns ) funNames.add(f==null ? "?" : f._name);
                _retained.put(nnn,
                    "stored into static field(s) " + fields + " accessed from " + funNames
                    + ", not confined to the entry function; static retention outlives any "
                    + "frame frontier, so no free inserted");
            }
        }
    }

    // Function a static access executes in.  Stores carry control;
    // loads float (ctrl dropped), so cfgOf walks their ptr/mem inputs
    // to Start and finds no function.  For a floating load the uses
    // are the evidence: follow outputs forward to the first
    // controlled node on each path (a Call/Return/Store/Phi join in
    // the loading function) and take the function iff they all agree.
    // Disagreement or no controlled use means unknown, which the
    // confinement check treats as not confined -- conservative,
    // because a load we cannot place might be in a helper.
    private FunNode accessFun(Node n) {
        CFGNode at = cfgOf(n);
        if( at!=null && at.fun()!=null ) return at.fun();
        Set<FunNode> funs = new HashSet<>();
        Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Deque<Node> work = new ArrayDeque<>(n._outputs);
        int budget = 10000;
        while( !work.isEmpty() && budget-- > 0 ) {
            Node x = work.pop();
            if( x==null || !seen.add(x) ) continue;
            // A Parm output is the callee side of a call argument:
            // the load executed in the caller, so the Parm's function
            // is not evidence about where the load ran.
            if( x instanceof ParmNode ) continue;
            CFGNode c = x instanceof CFGNode cfg ? cfg
                : x.nIns()>0 && x.in(0) instanceof CFGNode cfg0 ? cfg0 : null;
            if( c!=null && c.fun()!=null ) { funs.add(c.fun()); continue; }
            work.addAll(x._outputs);
        }
        return funs.size()==1 ? funs.iterator().next() : null;
    }

    private SiteDecision classifySiteStrategy(PointsTo.Site site, NewNode nnn, String type,
                               List<String> frontier, int uses,
                               Map<CFGNode,Set<PointsTo.Site>> may) {
        // 1. Explicit user .del() on this site?
        Stats.decideScans++;
        for( Node n : _all ) {
            if( !(n instanceof CallNode call) || !isArrayDelete(call) ) continue;
            for( int i=0; i<call.nIns(); i++ ) {
                PointsTo.Points p = _pts.getPts(call.in(i));
                if( p!=null && p._sites.contains(site) )
                    return new SiteDecision(nnn, type, "FREE_AT_DEL", null,
                        "explicit user .del() on this array; runtime recycling not implemented in Simple",
                        frontier, uses);
            }
        }
        // 2. Retention boundary?  Before escape: a retained site also
        // escapes, but HEAP + free at the frontier is exactly the
        // unsound speculation retention forbids.
        String retained = _retained.get(nnn);
        if( retained!=null )
            return new SiteDecision(nnn, type, "RETAINED", null, retained, frontier, uses);
        // 3. Escape?
        String esc = escapeReason(site);
        if( esc!=null )
            return new SiteDecision(nnn, type, "HEAP", null,
                "escapes (" + esc + "); lifetime outlives the frame, keep heap + free at frontier",
                frontier, uses);
        // 4. Returned from a factory function?
        Stats.decideScans++;
        for( Node n : _all ) {
            if( !(n instanceof ReturnNode ret) ) continue;
            FunNode f = ret.fun();
            if( f==null || f.in(1) instanceof StartNode ) continue;
            PointsTo.Points p = _pts.getPts(ret.expr());
            if( p!=null && p._sites.contains(site) )
                return new SiteDecision(nnn, type, "CALLER_REGION", "caller",
                    "returned from factory " + f._name + "; allocate in the caller's region (hole passed down)",
                    frontier, uses);
        }
        CFGNode allocCfg = cfgOf(nnn);
        boolean loop = allocCfg!=null && inLoop(allocCfg);
        boolean ary = nnn._ts.isAry();
        // 5/6. Loop sites: growing array -> open tip; per-iteration death
        // -> iteration region; accumulation with uses after the loop ->
        // frame region (all objects share it, reclaimed after last use).
        if( loop ) {
            if( ary )
                return new SiteDecision(nnn, type, "OPEN_TIP", "frame",
                    "growing array in a loop; grow at the open stack tip, reclaim at frame end",
                    frontier, uses);
            boolean oldUsedAfter = false;
            for( CFGNode c : _uses.getOrDefault(site, Set.of()) )
                if( !inLoop(c) ) { oldUsedAfter = true; break; }
            if( !oldUsedAfter )
                return new SiteDecision(nnn, type, "ITERATION_REGION", "iteration",
                    "loop site; each iteration's object dies in its iteration (recency: old objects freeable)",
                    frontier, uses);
            return new SiteDecision(nnn, type, "FRAME_REGION", "frame",
                "loop site accumulating objects (e.g. a list) used after the loop; one frame region, reclaimed after the last use",
                frontier, uses);
        }
        // 7. Fixed size -> frame slot.
        if( nnn.size() instanceof ConstantNode )
            return new SiteDecision(nnn, type, "FIXED_SLOT", "frame",
                "known size, single object, dies in its frame; stack slot, no malloc/free",
                frontier, uses);
        // 8. Cannot prove.
        return new SiteDecision(nnn, type, "UNSUPPORTED", null,
            "cannot prove a lifetime (dynamic size, no loop, no factory return); error if too complex",
            frontier, uses);
    }

    // null if the site does not escape; otherwise a reason string.
    // NOTE: PointsTo escapes the arguments of indirect (function-value)
    // calls -- a callee summary proving non-retention does not exist yet,
    // so a factory result passed to a _noInline reader escapes here even
    // though nothing retains it.  That is a precise gap (see README), not
    // a proof that the object really outlives the frame.
    private String escapeReason(PointsTo.Site site) {
        if( _pts._escapes._sites.contains(site) ) return "in PointsTo _escapes";
        if( _pts._escapes._unknown && _uses.getOrDefault(site, Set.of()).isEmpty() && false )
            return "unknown";
        Stats.decideScans++;
        for( Node n : _all ) {
            if( n instanceof ReturnNode ret ) {
                FunNode f = ret.fun();
                if( f!=null && f.in(1) instanceof StartNode ) {
                    PointsTo.Points p = _pts.getPts(ret.expr());
                    if( p!=null && p._sites.contains(site) ) return "returned from main";
                }
            }
            if( n instanceof StoreNode st ) {
                PointsTo.Points vals = _pts.getPts(st.val());
                PointsTo.Points bases = _pts.getPts(st.ptr());
                if( vals!=null && vals._sites.contains(site) && bases!=null ) {
                    for( PointsTo.Site b : bases._sites )
                        if( _pts._escapes._sites.contains(b) )
                            return "stored into escaping object " + b.name();
                    if( bases._unknown ) return "stored through unknown base";
                }
            }
        }
        return null;
    }

    // ---------------------------------------------------------------
    public static void main(String[] args) throws Exception {
        if( args.length < 1 ) {
            System.err.println("usage: FirstNonUseAnalysis <program.smp> [arg] [sysdir]");
            System.exit(2);
        }
        String src = Files.readString(Path.of(args[0]));
        long arg = args.length > 1 ? Long.parseLong(args[1]) : 42;
        CodeGen code;
        if( args.length > 2 ) {
            // Programs using sys.* need the stdlib source dir.
            code = new CodeGen(args[2], "/tmp/cpa-out", null, "Main", src, 123, true, TypeInteger.BOT);
        } else {
            code = new CodeGen(src);
        }
        code.driver(CodeGen.Phase.Allocation);
        if( !code._allocation._pointsTo.verify() ) System.err.println("WARNING: PointsTo did not verify");
        List<SiteDecision> ds = run(code);
        System.out.println("== CPA decisions for " + args[0] + " ==");
        System.out.println("site           type             decision         region       uses frontier | reason");
        for( SiteDecision d : ds ) System.out.println(d);
        if( ds.isEmpty() ) System.out.println("(no NewNode allocation sites)");
        // Runtime check: drive to TypeCheck and interpret.
        try {
            code.driver(CodeGen.Phase.TypeCheck);
            System.out.println("Eval2(arg=" + arg + ") = " + Eval2.eval(code, arg));
        } catch( UnsupportedOperationException e ) {
            System.out.println("Eval2: " + e.getMessage());
        } catch( RuntimeException e ) {
            System.out.println("Eval2 failed: " + e);
        }
    }
}
