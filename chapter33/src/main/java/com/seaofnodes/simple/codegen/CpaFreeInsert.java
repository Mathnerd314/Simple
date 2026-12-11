package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.Eval2;
import com.seaofnodes.simple.node.*;
import com.seaofnodes.simple.type.*;
import java.nio.file.*;
import java.util.*;

/** Free insertion on top of the CpaFree analysis, with Allan's totality
 *  invariant: EVERY allocation is eventually freed -- no path may leak.
 *
 *  <h2>Modes (a refinement, not two passes)</h2>
 *  <ul>
 *  <li><b>Mode 1 (MODE_HEAP_FREE, default): the main pass.</b> Purely heap
 *      allocation + inserted free calls. Every allocation stays a NewNode
 *      -&gt; CALLOC, and every site gets a FreeNode spliced into the control
 *      + memory chains at its CPA frontier (the first CFG edge where
 *      may-use goes true -&gt; false), or right after the allocation if it
 *      is never used. No stack/region allocation in this mode. This mode
 *      is the correctness baseline.</li>
 *  <li><b>Mode 2 (MODE_STACK_REGION): the optimizing pass, a REFINEMENT
 *      of mode 1.</b> It USES the mode-1 free analysis to decide stack /
 *      region allocation: a site is eligible for a fixed frame slot /
 *      caller region / frame region / iteration region / open tip ONLY if
 *      the mode-1 analysis already placed a free for it (a frontier in
 *      its own function, or a proved lifetime ending at a frame/region
 *      boundary). The free's position + liveness proof are what authorize
 *      replacing heap+free with stack/region. The optimizing pass never
 *      invents a stack/region decision the free analysis did not already
 *      support; if it cannot prove it from the free analysis, the site
 *      stays heap+free. In this version the refinement is recorded as a
 *      reclamation (frame/region exit) and the FreeNode is simply not
 *      inserted -- the actual stack/region lowering of the NewNode is not
 *      yet implemented, so mode 2's measurable effect is the FreeNode
 *      count, which must be strictly smaller than mode 1's.</li>
 *  </ul>
 *
 *  <h2>Totality checker</h2>
 *  After insertion, for every NewNode site, on every control path from
 *  its allocation (CFG, including loop backedges and all exits): either
 *  (a) a FreeNode for that object occurs before the path ends, or (b) a
 *  recorded frame/region reclamation covering it occurs, or (c) the site
 *  was decided UNSUPPORTED and the compiler errored (no program emitted
 *  -- reported as a LEAK verdict here, since this driver does not abort
 *  the whole program for one site). No path may reach Stop/Return with a
 *  heap object still live and unfreed. The checker also verifies no
 *  FreeNode occurs before the last may-use (the frontier property, read
 *  back off CpaFree's may-use map) and no object is freed twice on any
 *  path (per-instance: a second free is only legal after a fresh
 *  allocation of the same site, e.g. the next loop iteration).
 *
 *  <h2>What this pass does NOT do</h2>
 *  It does not modify PointsTo, the parser, or any other phase; it
 *  only adds FreeNodes (and their CallEnd/CProj/Proj) and rewires control
 *  + memory inputs. It does not insert frees across functions: frontier
 *  edges in a callee (uses of a parameter that points to the site) are
 *  not insertion points -- the free belongs in the allocating function,
 *  after the call returns. Array .del() sites are left alone (the user
 *  call owns them). Note: try2 has no array .del() at all --
 *  Intrinsic.arrayDelete was removed with the old deletion machinery --
 *  so the FREE_AT_DEL branch in CpaFree is currently unreachable here;
 *  it is retained in case .del() returns.
 */
public final class CpaFreeInsert {

    public static final int MODE_HEAP_FREE = 1;
    public static final int MODE_STACK_REGION = 2;

    // ---- result records ---------------------------------------------

    /** One attempted insertion (or refinement / skip) for one site. */
    public static final class InsertedFree {
        public final CpaFree.Decision decision;
        public final FreeNode free;       // non-null iff status == INSERTED
        public final Node ptr;            // the pointer value freed (null unless INSERTED)
        public final String edge;         // "from->to", "from->end", "fallback"
        public final String status;       // INSERTED | REFINED | SKIPPED
        public final String detail;       // mem choice / reclamation / skip reason
        public final CFGNode afterBlock;  // block after the free (double-free DFS start)
        InsertedFree(CpaFree.Decision d, FreeNode f, Node p, String e, String s, String detail, CFGNode after) {
            decision=d; free=f; ptr=p; edge=e; status=s; this.detail=detail; afterBlock=after;
        }
        @Override public String toString() {
            return String.format("%-14s %-9s %-12s %s",
                "new#"+decision.site._nid, status, edge, detail);
        }
    }

    /** Per-site outcome for one run. */
    public static final class SiteRecord {
        public final CpaFree.Decision decision;
        public final PointsTo.Site site;
        public final List<InsertedFree> frees = new ArrayList<>();
        public String status;             // INSERTED | REFINED | UNSUPPORTED | FREE_AT_DEL | SKIPPED | LEAK
        public List<CFGNode> reclamation; // mode-2 boundary blocks (null unless REFINED)
        public String reclamationNote;
        public boolean factoryReturned;   // site is returned from a non-main function
        public final List<Node> callResultValues = new ArrayList<>(); // per-value frees (factory case)
        public final List<Node> transferredValues = new ArrayList<>(); // call-result values that escape via Return (checker-verified)
        SiteRecord(CpaFree.Decision d, PointsTo.Site s) { decision=d; site=s; }
    }

    /** Totality verdicts, per site and overall. */
    public static final class TotalityResult {
        public boolean ok = true;
        public final List<String> failures = new ArrayList<>();
        public final Map<String,String> perSite = new LinkedHashMap<>();
        void fail(String site, String msg) {
            ok = false; perSite.put(site, msg); failures.add(site+": "+msg);
        }
        void pass(String site, String msg) { perSite.put(site, msg); }
    }

    /** Everything one mode run produced. */
    public static final class RunResult {
        public final int mode;
        public final List<CpaFree.Decision> decisions;
        public final List<SiteRecord> sites;
        public final TotalityResult totality;
        public Object evalResult;
        public String evalError;
        public int freeCount, heapSites, refinedSites, unsupportedSites, skippedSites, transferredSites;
        RunResult(int mode, List<CpaFree.Decision> ds, List<SiteRecord> ss, TotalityResult t) {
            this.mode=mode; decisions=ds; sites=ss; totality=t;
        }
    }

    // ---- instrumentation (CPA_STATS=1) ---------------------------------
    static final class Stats {
        static long cfgOfCalls, useOperandScans, mayUseForValueCalls, frontierForValueCalls;
        static long ptrForEdgeCalls, rewireMemCalls, rewireMemUses, insertOnEdgeCalls;
        static long inLoopCalls, reachesCalls, coverageVisits, doubleFreeVisits;
        static long factorySites, factoryValues;
        static String summary() {
            return "cfgOf=" + cfgOfCalls + " useOperandScans=" + useOperandScans
                + " mayUseForValue=" + mayUseForValueCalls + " frontierForValue=" + frontierForValueCalls
                + " ptrForEdge=" + ptrForEdgeCalls + " rewireMem=" + rewireMemCalls + "/" + rewireMemUses
                + " insertOnEdge=" + insertOnEdgeCalls + " inLoop=" + inLoopCalls + " reaches=" + reachesCalls
                + " coverageVisits=" + coverageVisits + " doubleFreeVisits=" + doubleFreeVisits
                + " factorySites=" + factorySites + " factoryValues=" + factoryValues;
        }
    }

    // ---- engine ------------------------------------------------------

    /** One frontier edge, parsed from a Decision's "from->to" / "from->end" string. */
    private record Edge(CFGNode from, CFGNode to, String text) {}

    private final CodeGen _code;
    private final CpaFree _cpa;
    private final int _mode;
    private final List<Node> _all = new ArrayList<>();
    private final List<CFGNode> _cfg = new ArrayList<>();
    private final Map<Integer,Node> _byNid = new HashMap<>();
    private final Map<CFGNode,List<CFGNode>> _succ = new IdentityHashMap<>();
    private final Map<CFGNode,List<CFGNode>> _pred = new IdentityHashMap<>();
    private final List<SiteRecord> _sites = new ArrayList<>();

    // Block -> (site -> first pointer operand of a use of that site in
    // the block), built once up front. The naive useOperandInBlock
    // scanned ALL nodes (with a cfgOf walk each) for every predecessor
    // block visited by ptrForEdge's BFS -- on TicTacToe+sys that is
    // ~10,900 nodes x ~1,000s of blocks, i.e. the state explosion.
    // This index is the coverage fix: a block's use-set is computed
    // once and reused (a covered state is not re-explored). It records
    // the FIRST operand in _all order per (block, site), exactly as
    // useOperandInBlock returned it, including the CallEnd attribution
    // (a call's operand also counts at its CallEnd block).
    private final Map<CFGNode,Map<PointsTo.Site,Node>> _blockUse = new IdentityHashMap<>();

    private void buildBlockUseIndex() {
        for( Node n : _all ) {
            CFGNode at = cfgOf(n);
            if( at==null ) continue;
            for( int i=0; i<n.nIns(); i++ ) {
                Node x = n.in(i);
                if( x==null || !(x._type instanceof TypeMemPtr) ) continue;
                PointsTo.Points p = _code._allocation._pointsTo.getPts(x);
                if( p==null ) continue;
                for( PointsTo.Site s : p._sites ) {
                    _blockUse.computeIfAbsent(at, k -> new IdentityHashMap<>()).putIfAbsent(s, x);
                    if( n instanceof CallNode call && call.cend()!=null )
                        _blockUse.computeIfAbsent(call.cend(), k -> new IdentityHashMap<>()).putIfAbsent(s, x);
                }
            }
        }
    }

    private CpaFreeInsert(CodeGen code, int mode) {
        _code = code; _mode = mode;
        _cpa = CpaFree.analyze(code);
    }

    /** Run one mode end to end (analysis + insertion + totality check) on
     *  a graph already driven to PointsTo. Does not drive further. */
    public static RunResult run(CodeGen code, int mode) {
        long t0 = System.currentTimeMillis();
        CpaFreeInsert e = new CpaFreeInsert(code, mode);
        long tAnalyze = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        e.collect();
        e.precomputeFun();
        e.buildCFG();
        e.buildBlockUseIndex();
        long tCollect = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        e.insertAll();
        long tInsert = System.currentTimeMillis()-t0;
        if( CpaFree.Stats.on() )
            System.err.println("INSERT_STATS mode=" + mode + " ms analyze=" + tAnalyze
                + " collect=" + tCollect + " insertAll=" + tInsert + " " + Stats.summary());
        t0 = System.currentTimeMillis();
        TotalityResult t = e.checkTotality();
        long tCheck = System.currentTimeMillis()-t0;
        if( CpaFree.Stats.on() )
            System.err.println("INSERT_STATS mode=" + mode + " ms checkTotality=" + tCheck + " " + Stats.summary());
        RunResult r = new RunResult(mode, e._cpa.decisions(), e._sites, t);
        r.freeCount = e.countFrees();
        for( SiteRecord s : e._sites ) {
            switch( s.status ) {
            case "INSERTED" -> r.heapSites++;
            case "REFINED" -> r.refinedSites++;
            case "UNSUPPORTED" -> r.unsupportedSites++;
            case "TRANSFERRED" -> r.transferredSites++;
            default -> r.skippedSites++;
            }
        }
        return r;
    }

    // ---- graph walk (mirrors CpaFree.collect/buildCFG) --------------

    private void collect() {
        _code._start.walk(n -> { _all.add(n); _byNid.put(n._nid, n);
            if( n instanceof CFGNode c ) _cfg.add(c); return null; });
    }

    private void buildCFG() {
        for( CFGNode c : _cfg ) { _succ.put(c,new ArrayList<>()); _pred.put(c,new ArrayList<>()); }
        for( CFGNode c : _cfg ) {
            if( c instanceof StopNode || c instanceof StopCUNode ) continue;
            for( int i=0; i<c.nOuts(); i++ ) {
                Node o = c.out(i);
                if( !(o instanceof CFGNode s) || !_succ.containsKey(s) ) continue;
                if( s instanceof XCtrlNode ) continue;
                if( s == _code._start ) continue;
                if( s instanceof FunNode ) continue;
                if( funOf(s)!=null && funOf(s).summary()!=null ) continue;
                if( funOf(c)!=null && funOf(c).summary()!=null ) continue;
                _succ.get(c).add(s);
                _pred.get(s).add(c);
            }
        }
    }

    /** Enclosing function of a CFG node, with cycle detection. Simple's
     *  CFGNode.fun() walks idom() (= cfg(0)) until it hits a FunNode,
     *  and spins forever if the cfg(0) chain cycles -- which an
     *  insertion splice can create (a Region whose input 0 becomes the
     *  free's ctrlOut, whose chain leads back through the Region). This
     *  bounded version returns null on a cycle (the edge/site is then
     *  skipped, not mis-inserted) and reports the node once.
     *
     *  Identity set: Node.equals is STRUCTURAL (same class + same
     *  inputs), so a plain HashSet would falsely report a "cycle"
     *  whenever the chain passes two distinct-but-equal nodes.
     *  NOTE: walk idom(), NOT cfg(0): idom() is overridden in
     *  LoopNode (entry), RegionNode, CallEndNode, FunNode,
     *  StartCUNode and StartNode (null), so cfg(0) gives a
     *  different -- and wrong -- chain. BUT idom() itself is only
     *  safe on the ORIGINAL graph: RegionNode.idom recomputes via
     *  domLCA, which never converges once a splice creates an idom
     *  cycle (CProjNode#3859 in TicTacToe), so after insertion
     *  starts funOf must never call idom(). Hence two paths:
     *  precomputeFun() runs funOfIdom over every original block
     *  BEFORE insertAll (idom is still safe then); after that,
     *  funOf answers from the memo, and the fallback for nodes
     *  created by insertion walks the ctrl (in(0)) chain -- which
     *  the splice builds as a linear chain into the target
     *  function -- using memoized lookups only, never idom(). */
    private FunNode funOf(CFGNode c) {
        if( _funMemo.containsKey(c) ) return _funMemo.get(c);
        FunNode r = funOfCtrl(c);
        _funMemo.put(c, r);
        return r;
    }

    private final Map<CFGNode,FunNode> _funMemo = new IdentityHashMap<>();

    /** Fill the memo for every original block, via idom(). Call once,
     *  after collect(), before buildCFG()/insertAll(), while idom()
     *  is still safe. The function of a node does not change under
     *  insertion, so the pre-insertion value stays correct and keeps
     *  later queries immune to an idom cycle a splice may create. */
    private void precomputeFun() {
        for( CFGNode c : _cfg )
            if( !_funMemo.containsKey(c) ) _funMemo.put(c, funOfIdom(c));
    }

    private FunNode funOfIdom(CFGNode c) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        while( c!=null && !(c instanceof FunNode) ) {
            if( !seen.add(c) ) {
                if( CpaFree.Stats.on() )
                    System.err.println("INSERT_CYCLE funOf cycle at "
                        + c.getClass().getSimpleName() + "#" + c._nid);
                return null;
            }
            c = c.idom();
        }
        return (FunNode)c;
    }

    /** Function of a node created by insertion, via its ctrl chain.
     *  Never calls idom(). Walks in(0), consulting the memo at each
     *  step; the splice builds ctrl chains that lead into the target
     *  function, so the walk hits a memoized original block. */
    private FunNode funOfCtrl(CFGNode c) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        while( c!=null && !(c instanceof FunNode) ) {
            if( _funMemo.containsKey(c) ) return _funMemo.get(c);
            if( !seen.add(c) ) return null;
            Node n0 = c.nIns()>0 ? c.in(0) : null;
            if( !(n0 instanceof CFGNode) ) return null;
            c = (CFGNode)n0;
        }
        return (FunNode)c;
    }

    private CFGNode headOf(CFGNode c) {
        while( c!=null && !c.blockHead() ) {
            CFGNode p = c.nIns()>0 ? c.cfg(0) : null;
            if( p==null || p==c ) break;
            c = p;
        }
        return c;
    }

    /** A genuine CONTROL-typed node to use as a call's ctrl input. A
     *  CallEnd is a blockHead but its _type is a (ctrl, mem, result)
     *  tuple, so it can never be a CallNode's ctrl (the CallNode would
     *  compute a tuple type and its CallEnd would compute dead, which
     *  makes the CProj XCONTROL and breaks LoopTree/GCM). The control
     *  that actually continues after a call is the CallEnd's idx-0
     *  CProj, so map a CallEnd to it (reusing the existing projection). */
    private Node ctrlFor(Node n) {
        if( n instanceof CallEndNode ce ) {
            for( Node o : ce._outputs )
                if( o instanceof CProjNode p && p._idx==0 ) return p;
            return new CProjNode(ce, 0, ScopeNode.CTRL).init();
        }
        return n;
    }

    private CFGNode cfgOf(Node n) {
        Stats.cfgOfCalls++;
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

    // Dominated blocks per dominator, computed by reachability over
    // this pass's own _succ graph (never Simple's idom()/domLCA, which
    // spins on a cyclic idom chain -- RegionNode.idom recomputes via
    // domLCA and never converges there, e.g. CProjNode#3859).
    private final Map<CFGNode,Set<CFGNode>> _domCache = new IdentityHashMap<>();

    /** Bounded domination: does dom dominate sub? A block ub is
     *  dominated by S iff it is reachable from S but NOT reachable
     *  from its function's entry without passing through S. Both
     *  reachability sets are BFSs over _succ (intra-function only),
     *  computed once per S and cached. Returns false when S has no
     *  determinable function (conservative). */
    private boolean dominates(CFGNode dom, CFGNode sub) {
        if( dom==null || sub==null ) return false;
        Set<CFGNode> dominated = _domCache.get(dom);
        if( dominated==null ) {
            dominated = dominatedSet(dom);
            _domCache.put(dom, dominated);
        }
        return dominated.contains(sub);
    }

    private Set<CFGNode> dominatedSet(CFGNode dom) {
        FunNode fun = funOf(dom);
        Set<CFGNode> out = Collections.newSetFromMap(new IdentityHashMap<>());
        if( fun==null ) return out;
        Set<CFGNode> fromDom = reachable(dom, fun, null);
        Set<CFGNode> withoutDom = reachable(fun, fun, dom);
        for( CFGNode b : fromDom ) if( !withoutDom.contains(b) ) out.add(b);
        return out;
    }

    /** Blocks reachable from `from` over _succ, staying in function
     *  `fun`, never entering `blocked` (null = no block). */
    private Set<CFGNode> reachable(CFGNode from, FunNode fun, CFGNode blocked) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Deque<CFGNode> work = new ArrayDeque<>();
        if( from!=blocked ) work.add(from);
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            if( b==blocked ) continue;
            if( funOf(b)!=fun ) continue;
            if( !seen.add(b) ) continue;
            for( CFGNode s : _succ.getOrDefault(b, List.of()) )
                if( s!=blocked ) work.add(s);
        }
        return seen;
    }

    private PointsTo.Site findSite(NewNode nnn) {
        for( PointsTo.Site s : _code._allocation._pointsTo._sites.values() )
            if( s._node == nnn ) return s;
        return null;
    }

    private int countFrees() {
        int n = 0;
        for( Node x : _all ) if( x instanceof FreeNode ) n++;
        return n;
    }

    // The main function is the entry FunNode reached from the program
    // Start. NOTE: do NOT test `in(1) instanceof StartNode` -- a
    // StartCUNode (the entry of every top-level function) extends
    // StartNode, so that test matches make_noInline too. CpaFree's own
    // inMainFun has this flaw; it is left as is here to avoid changing
    // its decision table, but this pass must distinguish main correctly.
    private boolean isMainFun(FunNode f) {
        return f!=null && f.in(1)==_code._start;
    }

    // One FreeNode per (pointer value, edge): a call-result value's
    // points-to set can contain many sites, and every site sharing the
    // value denotes the same runtime object -- freeing it once per site
    // is a multi-free of the same object. The first site to insert at
    // an edge owns the FreeNode; later sites reference it in their own
    // record (status INSERTED, same free/ptr/afterBlock) so per-site
    // coverage still sees it. Keyed by pointer value, then edge text
    // ("from->to", or "fallback@<block>" for the end-of-block fallback).
    private final Map<Node,Map<String,InsertedFree>> _sharedFrees = new IdentityHashMap<>();

    private void insertSharedOnEdge(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                    CpaFree.Decision d, Edge e, Node ptr) {
        Map<String,InsertedFree> byEdge = _sharedFrees.computeIfAbsent(ptr, k -> new HashMap<>());
        InsertedFree shared = byEdge.get(e.text());
        if( shared!=null ) {
            rec.frees.add(new InsertedFree(d, shared.free, ptr, e.text(), "INSERTED",
                "shared free at edge "+e.text()+" (first inserted for this value)", shared.afterBlock));
            return;
        }
        int before = rec.frees.size();
        insertOnEdge(rec, site, nnn, d, e.from(), e.to(), e.text(), ptr);
        if( rec.frees.size()>before ) {
            InsertedFree added = rec.frees.get(rec.frees.size()-1);
            if( added.status.equals("INSERTED") ) byEdge.put(e.text(), added);
        }
    }

    private void insertSharedAtBlockEnd(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                        CpaFree.Decision d, CFGNode B, Node M, Node ptr, String label) {
        String key = "fallback@" + (B==null ? -1 : B._nid);
        Map<String,InsertedFree> byEdge = _sharedFrees.computeIfAbsent(ptr, k -> new HashMap<>());
        InsertedFree shared = byEdge.get(key);
        if( shared!=null ) {
            rec.frees.add(new InsertedFree(d, shared.free, ptr, label, "INSERTED",
                "shared fallback free (first inserted for this value)", shared.afterBlock));
            return;
        }
        int before = rec.frees.size();
        insertAtBlockEnd(rec, site, nnn, d, B, M, ptr, label);
        if( rec.frees.size()>before ) {
            InsertedFree added = rec.frees.get(rec.frees.size()-1);
            if( added.status.equals("INSERTED") ) byEdge.put(key, added);
        }
    }

    // ---- insertion ----------------------------------------------------

    private void insertAll() {
        for( CpaFree.Decision d : _cpa.decisions() ) {
            if( !(d.site instanceof NewNode nnn) ) continue;
            long t0 = System.currentTimeMillis();
            PointsTo.Site site = findSite(nnn);
            SiteRecord rec = new SiteRecord(d, site);
            _sites.add(rec);
            if( site==null ) { rec.status="SKIPPED"; rec.reclamationNote="no PointsTo site"; continue; }
            insertForSite(rec, site, nnn, d);
            if( CpaFree.Stats.on() )
                System.err.println("INSERT_SITE new#" + nnn._nid + " " + d.kind
                    + " frontierEdges=" + d.frontier.size()
                    + " ms=" + (System.currentTimeMillis()-t0) + " " + Stats.summary());
        }
    }

    private void insertForSite(SiteRecord rec, PointsTo.Site site, NewNode nnn, CpaFree.Decision d) {
        CFGNode allocCfg = cfgOf(nnn);
        FunNode siteFun = allocCfg==null ? null : funOf(allocCfg);

        // Frontier edges in the allocating function only. Edges in a
        // callee are uses of a parameter pointing at the site, not
        // insertion points: the free belongs in the allocating function,
        // after the call returns.
        List<Edge> edges = new ArrayList<>();
        for( String fe : d.frontier ) {
            int arrow = fe.indexOf("->");
            int fromNid = Integer.parseInt(fe.substring(0, arrow));
            String toS = fe.substring(arrow+2);
            Node fromN = _byNid.get(fromNid);
            if( !(fromN instanceof CFGNode from) ) continue;
            if( funOf(from)!=siteFun ) continue;           // other function, or Start/StartCU (fun null)
            if( toS.equals("end") ) { edges.add(new Edge(from, null, fe)); continue; }
            Node toN = _byNid.get(Integer.parseInt(toS));
            if( !(toN instanceof CFGNode to) ) continue;
            if( funOf(to)!=siteFun ) continue;
            edges.add(new Edge(from, to, fe));
        }

        // Uses of this site inside its own function? The fallback (free
        // right after the allocation) is only sound when there are none.
        boolean usesInFun = false;
        for( CFGNode u : _cpa.uses().getOrDefault(site, Set.of()) )
            if( funOf(u)==siteFun ) { usesInFun = true; break; }

        switch( d.kind ) {
        case "UNSUPPORTED" -> {
            rec.status = "UNSUPPORTED";
            rec.reclamationNote = "no lifetime proof; compiler must error, no program emitted for this site";
            return;
        }
        case "FREE_AT_DEL" -> {
            rec.status = "FREE_AT_DEL";
            rec.reclamationNote = "user .del() owns this site; no FreeNode inserted";
            return;
        }
        default -> {}
        }

        // Factory-returned site: the object escapes via Return to a
        // caller, so the site denotes one runtime object per call.
        // The mode-1 free analysis for it is the per-value analysis:
        // every call-result value gets a free (at its frontier, or
        // right after the call if never used).
        boolean factoryReturned = isFactoryReturned(site, nnn, siteFun);
        List<Node> callVals = List.of();
        if( factoryReturned ) {
            Stats.factorySites++;
            rec.factoryReturned = true;
            callVals = findCallResultValues(site);
            Stats.factoryValues += callVals.size();
            rec.callResultValues.addAll(callVals);
        }

        boolean mode1WouldFree = factoryReturned ? !callVals.isEmpty() : (!edges.isEmpty() || !usesInFun);
        boolean refine = _mode==MODE_STACK_REGION && isStackRegionKind(d.kind) && mode1WouldFree;
        if( refine ) {
            rec.status = "REFINED";
            rec.reclamation = reclamationBoundary(rec, site, nnn, d, edges, siteFun);
            rec.frees.add(new InsertedFree(d, null, null, edges.isEmpty() ? "fallback" : edges.get(0).text(),
                "REFINED", "mode-1 free analysis authorizes " + d.kind + "; " + rec.reclamationNote, null));
            return;
        }

        if( factoryReturned ) { insertFactoryValues(rec, site, nnn, d); return; }

        if( edges.isEmpty() ) {
            // Never used in its own function: free right after the allocation.
            if( usesInFun ) {
                rec.status = "SKIPPED";
                rec.reclamationNote = "uses in own function but no in-function frontier edge; not inserted (needs statement-level frontier)";
                return;
            }
            CFGNode B = cfgOf(nnn);
            Node M = memProjOf(nnn);
            insertSharedAtBlockEnd(rec, site, nnn, d, B, M, ptrFor(nnn), "fallback");
            rec.status = "INSERTED";
            return;
        }
        for( Edge e : edges ) insertSharedOnEdge(rec, site, nnn, d, e, ptrForEdge(site, nnn, e.from(), e.to()));
        rec.status = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED")) ? "INSERTED" : "SKIPPED";
        if( rec.status.equals("SKIPPED") && rec.reclamationNote==null )
            rec.reclamationNote = "all frontier edges skipped (see per-edge notes)";
    }

    /** Is this site returned from a non-main function? Then the object
     *  escapes via Return to a caller: no free belongs in this function,
     *  and the site denotes one runtime object per call of the factory.
     *  Each call-result value gets its own free at ITS frontier. */
    private boolean isFactoryReturned(PointsTo.Site site, NewNode nnn, FunNode siteFun) {
        if( siteFun==null ) return false;
        if( isMainFun(siteFun) ) return false;
        for( CFGNode c : _cfg ) {
            if( c instanceof ReturnNode ret && funOf(ret)==siteFun ) {
                Node data = ret.in(2);
                PointsTo.Points p = data==null ? null : _code._allocation._pointsTo.getPts(data);
                if( p!=null && p._sites.contains(site) ) return true;
            }
        }
        return false;
    }

    /** Call-result values carrying the site: Proj idx2 of a CallEnd.
     *  A call result carrying a site allocated only in the factory must
     *  come from the factory (or a wrapper of it). */
    private List<Node> findCallResultValues(PointsTo.Site site) {
        List<Node> values = new ArrayList<>();
        for( Node n : _all ) {
            if( n instanceof ProjNode p && p._idx==2 && p.in(0) instanceof CallEndNode ) {
                PointsTo.Points pts = _code._allocation._pointsTo.getPts(p);
                if( pts!=null && pts._sites.contains(site) ) values.add(p);
            }
        }
        return values;
    }

    /** Per-value insertion for a factory-returned site. */
    private void insertFactoryValues(SiteRecord rec, PointsTo.Site site, NewNode nnn, CpaFree.Decision d) {
        List<Node> values = rec.callResultValues;
        if( values.isEmpty() ) {
            rec.status = "SKIPPED";
            rec.reclamationNote = "factory-returned site but no call-result value found carrying it";
            return;
        }
        for( Node v : values ) {
            CFGNode vcfg = cfgOf(v);
            FunNode vfun = vcfg==null ? null : funOf(vcfg);
            if( vfun==null ) {
                rec.frees.add(new InsertedFree(d, null, null, "value#"+v._nid, "SKIPPED",
                    "no function for call-result value", null));
                continue;
            }
            List<Edge> vedges = frontierForValue(v, vfun);
            if( vedges.isEmpty() ) {
                if( valueEscapes(v, vfun) ) {
                    // Transferred to the caller via Return: no free in
                    // this function. (The caller's call-result value is
                    // checked separately; freeing here would hand the
                    // caller a freed pointer.)
                    rec.frees.add(new InsertedFree(d, null, null, "value#"+v._nid, "SKIPPED",
                        "value escapes via Return; freed on the caller's call-result value", null));
                    continue;
                }
                // Never used in its function: free right after the call.
                Node M = null;
                if( vcfg instanceof CallEndNode cend ) {
                    for( Node o : cend._outputs )
                        if( o instanceof ProjNode p && p._idx==1 ) { M = p; break; }
                    if( M==null ) M = new ProjNode(cend, 1, ScopeNode.MEM0).init();
                }
                if( M==null ) {
                    rec.frees.add(new InsertedFree(d, null, null, "value#"+v._nid, "SKIPPED",
                        "no mem after the call", null));
                    continue;
                }
                insertSharedAtBlockEnd(rec, site, nnn, d, vcfg, M, v, "value#"+v._nid+"-fallback");
            } else {
                for( Edge e : vedges ) insertSharedOnEdge(rec, site, nnn, d, e, v);
            }
        }
        boolean anyInserted = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
        boolean allEscaped = !values.isEmpty()
            && values.stream().allMatch(v -> rec.frees.stream().anyMatch(f ->
                f.status.equals("SKIPPED") && f.edge.equals("value#"+v._nid)
                && f.detail!=null && f.detail.startsWith("value escapes via Return")));
        rec.status = anyInserted ? "INSERTED" : allEscaped ? "TRANSFERRED" : "SKIPPED";
        if( rec.status.equals("SKIPPED") && rec.reclamationNote==null )
            rec.reclamationNote = "all call-result values skipped (see per-value notes)";
        if( rec.status.equals("TRANSFERRED") && rec.reclamationNote==null )
            rec.reclamationNote = "all call-result values escape via Return; freed on caller values";
    }

    /** Mem output Proj (idx1) of a NewNode, creating it if absent. */
    private Node memProjOf(NewNode nnn) {
        for( Node o : nnn._outputs )
            if( o instanceof ProjNode p && p._idx==1 ) return p;
        return new ProjNode(nnn, 1, ScopeNode.MEM0).init();
    }

    private static boolean isStackRegionKind(String kind) {
        return switch( kind ) {
        case "FIXED_SLOT", "CALLER_REGION", "FRAME_REGION", "ITERATION_REGION", "OPEN_TIP" -> true;
        default -> false;
        };
    }

    /** Frame/region-exit boundary blocks whose traversal the totality
     *  checker treats as covering the site (mode 2 only). */
    private List<CFGNode> reclamationBoundary(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                              CpaFree.Decision d, List<Edge> edges, FunNode siteFun) {
        switch( d.kind ) {
        case "FIXED_SLOT", "OPEN_TIP" -> {
            // Reclaimed at frame exit: every path reaches a Return of this function.
            List<CFGNode> b = new ArrayList<>();
            for( CFGNode c : _cfg )
                if( c instanceof ReturnNode && funOf(c)==siteFun ) b.add(headOf(c));
            rec.reclamationNote = "reclaimed at frame exit (Returns of " + siteFun._name + ")";
            return b;
        }
        case "CALLER_REGION" -> {
            if( isMainFun(siteFun) ) {
                List<CFGNode> b = new ArrayList<>();
                for( CFGNode c : _cfg )
                    if( c instanceof ReturnNode && funOf(c)==siteFun ) b.add(headOf(c));
                rec.reclamationNote = "reclaimed at caller frame exit (site inlined into main)";
                return b;
            }
            // Non-inlined factory: the reclamation is the CALLER's frame
            // exit, which this checker cannot verify inside the factory.
            rec.reclamationNote = "reclaimed at caller frame exit (cross-function; NOT verifiable by this checker)";
            return List.of();
        }
        case "FRAME_REGION", "ITERATION_REGION" -> {
            // Region reset at the frontier: the frontier successor blocks
            // are the reset points.
            List<CFGNode> b = new ArrayList<>();
            for( Edge e : edges ) if( e.to()!=null ) b.add(headOf(e.to()));
            rec.reclamationNote = "region reset at frontier successors " + b.stream().map(x -> "#"+x._nid).toList();
            return b;
        }
        default -> { rec.reclamationNote = "no reclamation for kind " + d.kind; return List.of(); }
        }
    }

    /** Diagnostic: for a frontier edge, what use does ptrForEdge see in
     *  the edge source's own block, what does it return, and which
     *  value-Phis carrying the site sit at the source block / successor.
     *  Gated on CPA_PTR_DIAG=1. Temporary: remove once the fix lands. */
    private void ptrDiag(PointsTo.Site site, CFGNode c, CFGNode s, Node ret) {
        if( !"1".equals(System.getenv("CPA_PTR_DIAG")) ) return;
        CFGNode hc = headOf(c);
        Node inHead = hc==null ? null : useOperandInBlock(hc, site);
        StringBuilder sb = new StringBuilder("PTR_DIAG site#"+site._node._nid+" edge="+c._nid+"->"+(s==null?"end":s._nid));
        sb.append(" cIsHead=").append(c.blockHead()).append(" headOfC=").append(hc==null?-1:hc._nid)
          .append("(").append(hc==null?"?":hc.getClass().getSimpleName()).append(")");
        sb.append(" useInHead=").append(inHead==null?-1:inHead._nid)
          .append("(").append(inHead==null?"?":inHead.getClass().getSimpleName()).append(")");
        sb.append(" ret=").append(ret==null?-1:ret._nid)
          .append("(").append(ret==null?"?":ret.getClass().getSimpleName()).append(")");
        for( CFGNode at : new CFGNode[]{ hc, s } ) {
            if( at==null ) continue;
            for( Node o : new ArrayList<>(at._outputs) ) {
                if( o instanceof PhiNode phi && !(phi instanceof MemPhiNode) ) {
                    PointsTo.Points p = _code._allocation._pointsTo.getPts(phi);
                    if( p!=null && p._sites.contains(site) ) {
                        sb.append(" phi@").append(at._nid).append("=#").append(phi._nid)
                          .append(" pts=").append(p._sites.stream().map(x -> "#"+x._node._nid).toList())
                          .append(" unk=").append(p._unknown)
                          .append(" ins=[");
                        for( int i=1; i<phi.nIns(); i++ ) {
                            Node in = phi.in(i);
                            sb.append(i).append(":").append(in==null?-1:in._nid).append(" ");
                        }
                        sb.append("]");
                    }
                }
            }
        }
        System.err.println(sb);
    }

    /** The pointer value for the site: the existing Proj0 of the NewNode. */
    private Node ptrFor(NewNode nnn) {
        for( Node o : nnn._outputs )
            if( o instanceof ProjNode p && p._idx==0 ) return p;
        return new ProjNode(nnn, 0, "free_ptr").init();
    }

    /** The pointer operand of a use node that carries the site, if any:
     *  the first input whose points-to set contains the site. For a
     *  Load/Store that is the base pointer, for a Call an argument, for
     *  a Return the returned value, for an Escape the escaped object. */
    private Node ptrOperand(Node useNode, PointsTo.Site site) {
        for( int i=0; i<useNode.nIns(); i++ ) {
            Node x = useNode.in(i);
            if( x==null || !(x._type instanceof TypeMemPtr) ) continue;
            PointsTo.Points p = _code._allocation._pointsTo.getPts(x);
            if( p!=null && p._sites.contains(site) ) return x;
        }
        return null;
    }

    /** Does value v flow into value w? v==w, or w is a Phi with an input
     *  v flows into. (SSA: a value reaches a use directly or through a
     *  Phi; there are no copy nodes.) Iterative: the recursive form
     *  overflows the stack on cyclic loop Phis (a Phi whose backedge
     *  input leads back to itself). */
    private boolean flowsInto(Node v, Node w) {
        if( v==w ) return true;
        if( !(w instanceof PhiNode) ) return false;
        Set<Node> seen = new HashSet<>();
        Deque<Node> work = new ArrayDeque<>(List.of(w));
        while( !work.isEmpty() ) {
            Node x = work.pop();
            if( x==v ) return true;
            if( !seen.add(x) ) continue;
            if( x instanceof PhiNode phi )
                for( int i=1; i<phi.nIns(); i++ )
                    if( phi.in(i)!=null ) work.add(phi.in(i));
        }
        return false;
    }

    /** Execution block of a value: the block where it is computed.
     *  Normally cfgOf(v) -- except a Proj of a CallEnd, whose cfgOf is
     *  the CallEnd itself. For an ORIGINAL call that is right (the
     *  CallEnd is connected to its call in _succ). For an INSERTED
     *  FreeNode it is not: a FreeNode is a CallNode but not a CFGNode,
     *  so _succ has no edge from the free's ctrl block into its
     *  CallEnd, and the CallEnd dominates nothing -- so a mem value
     *  that IS the output of an earlier free at the very same edge
     *  wrongly fails the dominance check (42 TicTacToe edges). Resolve
     *  a free's Proj through its CallEnd to the free's ctrl block,
     *  which is where the value is computed for GCM purposes. */
    private CFGNode defBlock(Node v) {
        if( v instanceof ProjNode p && p.in(0) instanceof CallEndNode ce
            && ce.in(0) instanceof FreeNode f && f.in(0) instanceof CFGNode c )
            return headOf(c);
        return cfgOf(v);
    }

    /** Pointer operand of a use of the site in block b, if any. A use
     *  counts if its controlling block is b, or (for a call) if its
     *  CallEnd is b. Served from the _blockUse index (built once), not
     *  by scanning all nodes: same first-in-_all-order result, O(1). */
    private Node useOperandInBlock(CFGNode b, PointsTo.Site site) {
        Stats.useOperandScans++; // now an index lookup, not a full scan
        Map<PointsTo.Site,Node> m = _blockUse.get(b);
        return m==null ? null : m.get(site);
    }

    /** The pointer value live at frontier edge (c,s) -- the value the
     *  free must pass to libc free. It is NOT always the NewNode's Proj0:
     *  after a loop the live value is the loop-exit Phi, and the raw Proj0
     *  is an in-loop value the scheduler cannot place outside the loop
     *  (it NPEs in GlobalCodeMotion). So: for a Region successor, take
     *  the value-Phi input for predecessor c; otherwise take the pointer
     *  operand of the nearest use backward from c; fall back to Proj0. */
    private Node ptrForEdge(PointsTo.Site site, NewNode nnn, CFGNode c, CFGNode s) {
        Stats.ptrForEdgeCalls++;
        if( s instanceof RegionNode r ) {
            for( Node o : new ArrayList<>(r._outputs) ) {
                if( o instanceof PhiNode phi && !(phi instanceof MemPhiNode) ) {
                    for( int i=1; i<phi.nIns(); i++ ) {
                        if( r.in(i)==c && phi.in(i)!=null ) {
                            PointsTo.Points p = _code._allocation._pointsTo.getPts(phi.in(i));
                            if( p!=null && p._sites.contains(site) ) { ptrDiag(site, c, s, phi.in(i)); return phi.in(i); }
                        }
                    }
                }
            }
        }
        // Backward BFS over predecessors, nearest use first. Scoped to
        // the allocating function: a free's pointer must be a value in
        // scope in this function, and the unscoped BFS wandered across
        // Return->CallEnd edges into the whole call graph (the other
        // half of the explosion). Uses come from the _blockUse index.
        FunNode fun = funOf(c);
        Set<CFGNode> seen = new HashSet<>();
        Deque<CFGNode> work = new ArrayDeque<>(List.of(c));
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            if( !seen.add(b) ) continue;
            Node op = useOperandInBlock(b, site);
            if( op!=null ) { ptrDiag(site, c, s, op); return op; }
            for( CFGNode p : _pred.getOrDefault(b, List.of()) )
                if( fun==null || funOf(p)==fun ) work.add(p);
        }
        Node fb = ptrFor(nnn);
        ptrDiag(site, c, s, fb);
        return fb;
    }

    /** May-use of one VALUE (not one site): CFG nodes from which a use
     *  of value v is reachable. UNION semantics: a use counts if ANY
     *  pointer input of the use node has v flowing into it, regardless
     *  of which site the use is attributed to. A call-result value's
     *  points-to set can contain many sites, and every site sharing
     *  the value denotes the SAME runtime object; the value's lifetime
     *  ends at its last use over all of them, and one free covers all
     *  sharing sites. (The per-site filter previously used here made
     *  each site free the same value independently -- a multi-free.)
     *  A FreeNode is a kill, not a read: it is not counted as a use,
     *  or a second free downstream would look like a use-after-free
     *  and the frontier would be pushed past an earlier free. A Call
     *  use also counts at its CallEnd (the callee reads the argument
     *  during the call). */
    private Map<CFGNode,Boolean> mayUseForValue(Node v) {
        Stats.mayUseForValueCalls++;
        Set<CFGNode> useLocs = new HashSet<>();
        for( Node n : _all ) {
            if( n instanceof FreeNode ) continue;
            boolean usesV = false;
            for( int i=0; i<n.nIns(); i++ ) {
                Node x = n.in(i);
                if( x==null || !(x._type instanceof TypeMemPtr) ) continue;
                if( flowsInto(v, x) ) { usesV = true; break; }
            }
            if( !usesV ) continue;
            CFGNode at = cfgOf(n);
            if( at!=null ) useLocs.add(at);
            if( n instanceof CallNode call && call.cend()!=null ) useLocs.add(call.cend());
        }
        Map<CFGNode,Boolean> may = new IdentityHashMap<>();
        for( CFGNode c : _cfg ) may.put(c, useLocs.contains(c));
        boolean changed = true;
        while( changed ) {
            changed = false;
            for( CFGNode c : _cfg ) {
                if( may.get(c) ) continue;
                for( CFGNode s : _succ.getOrDefault(c, List.of()) )
                    if( may.get(s) ) { may.put(c, true); changed = true; break; }
            }
        }
        return may;
    }

    /** Frontier edges for one value v in function vfun: edges where
     *  may-use(v) goes true -> false. A Return that returns v (directly
     *  or through a Phi) is NOT a frontier edge: the object escapes to
     *  the caller, it is not dead. Freeing just before the Return would
     *  hand the caller a freed pointer; the free belongs on the
     *  caller's call-result value instead (which findCallResultValues
     *  picks up separately). */
    private List<Edge> frontierForValue(Node v, FunNode vfun) {
        Stats.frontierForValueCalls++;
        Map<CFGNode,Boolean> may = mayUseForValue(v);
        List<Edge> out = new ArrayList<>();
        for( CFGNode c : _cfg ) {
            if( !may.get(c) || funOf(c)!=vfun ) continue;
            boolean lastUse = true;
            for( CFGNode s : _succ.getOrDefault(c, List.of()) ) {
                if( may.get(s) ) { lastUse = false; break; }
                if( s instanceof ReturnNode ret && ret.in(2)!=null && flowsInto(v, ret.in(2)) ) continue;
                if( funOf(s)==vfun ) out.add(new Edge(c, s, c._nid+"->"+s._nid));
            }
            if( lastUse && _succ.getOrDefault(c, List.of()).isEmpty() )
                out.add(new Edge(c, null, c._nid+"->end"));
        }
        return out;
    }

    // A CFG node is inside loop L iff L dominates it AND it can reach L
    // again (it lies on a cycle through L). Mirrors CpaFree.inLoop.
    private boolean inLoop(CFGNode c) {
        Stats.inLoopCalls++;
        for( CFGNode l : _cfg ) {
            if( !(l instanceof LoopNode) || l instanceof StartNode ) continue;
            if( dominates(l, c) && reaches(c, l) ) return true;
        }
        return false;
    }

    private boolean reaches(CFGNode from, CFGNode to) {
        Stats.reachesCalls++;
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

    /** The mem value live at edge (c,s): the mem the free must thread
     *  through. Prefers values defined at or before the edge, so the free
     *  is never ordered after a mem value defined in the successor block.
     *  Returns null if no such mem can be found (edge skipped). */
    private Node memAtEdge(CFGNode c, CFGNode s) {
        // 1. Successor with its own mem input.
        if( s instanceof ReturnNode || s instanceof CallNode ) return s.in(1);
        // 2. Region successor: the MemPhi input for predecessor c.
        if( s instanceof RegionNode r ) {
            for( Node o : new ArrayList<>(r._outputs) ) {
                if( o instanceof MemPhiNode phi ) {
                    for( int i=1; i<phi.nIns(); i++ )
                        if( r.in(i)==c ) return phi.in(i);
                }
            }
        }
        // 3. First mem-using data node in the successor block whose mem
        //    input is defined outside the successor block.
        CFGNode S = headOf(s);
        if( S!=null ) {
            for( Node o : new ArrayList<>(S._outputs) ) {
                if( o instanceof LoadNode || o instanceof StoreNode || o instanceof CallNode || o instanceof ReturnNode ) {
                    Node m = o.in(1);
                    if( m!=null && cfgOf(m)!=S ) return m;
                }
                // try2: EscapeNode was removed from chapter33 (only
                // GlobalEscapeNode remains, a different node); no
                // per-store escape node can appear here, so this
                // branch is dropped rather than ported.
            }
        }
        return null;
    }

    /** Rewire downstream uses of mem M to the free's mem output, on paths
     *  through the successor block S only. Single pass over a snapshot:
     *  mem is SSA, so replacing a direct use needs no propagation (a use
     *  that defines a new mem value keeps its own node). */
    private int rewireMem(Node M, Node memOut, CFGNode S, FreeNode free) {
        Stats.rewireMemCalls++;
        int n = 0;
        for( Node u : new ArrayList<>(M._outputs) ) {
            Stats.rewireMemUses++;
            if( u==free ) continue;
            if( u instanceof MemPhiNode phi ) {
                RegionNode r = (RegionNode)phi.region();
                for( int i=1; i<phi.nIns(); i++ ) {
                    if( phi.in(i)==M ) {
                        Node pred = r.in(i);
                        if( pred instanceof CFGNode pc && dominates(S, headOf(pc)) ) {
                            phi.setDef(i, memOut); n++;
                        }
                    }
                }
            } else {
                CFGNode ub = u instanceof CFGNode c ? headOf(c) : cfgOf(u);
                if( dominates(S, ub) ) {
                    for( int i=0; i<u.nIns(); i++ )
                        if( u.in(i)==M ) { u.setDef(i, memOut); n++; }
                }
            }
        }
        return n;
    }

    /** Splice one FreeNode onto edge (c,s), freeing the pointer value
     *  {@code ptr} (the value live at the frontier -- see ptrForEdge).
     *  Cases:
     *  - s is a Region: free at end of c's block; the Region input that
     *    was c becomes the free's ctrl output; the Region's MemPhi inputs
     *    for predecessor c that equal M become memOut.
     *  - s.in(0)==c and c is a block head: free at end of c's block;
     *    s.in(0) becomes the free's ctrl output.
     *  - s.in(0)==c and c is not a block head (If -&gt; CProj, Call -&gt;
     *    CallEnd): free at the start of s's block; s's successor T takes
     *    the free's ctrl output as its ctrl input.
     *  - s==null ("from-&gt;end"): free at end of c's block, before its
     *    terminal Return. */
    /** Like dominates(), but a def block with no function (the Start
     *  node: the program-entry memory) is available everywhere, so it
     *  dominates any in-function block. dominates() alone returns
     *  false there because its reachability is intra-function. */
    private boolean dominatesOrEntry(CFGNode dom, CFGNode sub) {
        if( dom==null || sub==null ) return false;
        if( funOf(dom)==null ) return true;
        return dominates(dom, sub);
    }

    /** GCM requires every value a free uses to be defined in a block
     *  that dominates the free's block. The may-use frontier does not
     *  guarantee this: a frontier edge can sit in a branch the
     *  allocation never reaches (e.g. the other arm of an If whose
     *  true arm holds the uses), so the pointer -- or the mem value --
     *  is not available there and GCM refuses to schedule the free:
     *  _doSchedLate walks the idom chain past the def block to null
     *  (NPE in better()). Such an edge is unplaceable, not merely
     *  unproven: record it SKIPPED and return false. */
    private boolean placeable(SiteRecord rec, CpaFree.Decision d, String edgeText,
                              Node ptr, Node mem, Node ctrlNode) {
        return placeable(rec, d, edgeText, ptr, mem, ctrlNode, null);
    }

    /** Diagnostic dump for a non-placeable edge: node kinds and block
     *  ids of the pointer, mem and free block, plus whether the
     *  allocation block dominates the free block. Gated on
     *  CPA_DOM_DIAG=1. Temporary: remove once the fix lands. */
    private void domDiag(NewNode nnn, String edgeText, Node ptr, Node mem, CFGNode fb, PointsTo.Site site) {
        if( !"1".equals(System.getenv("CPA_DOM_DIAG")) ) return;
        CFGNode allocB = nnn==null ? null : cfgOf(nnn);
        StringBuilder sb = new StringBuilder("DOM_DIAG site#"+(nnn==null?-1:nnn._nid)+" edge="+edgeText);
        sb.append(" allocB=").append(allocB==null?-1:allocB._nid).append("(").append(allocB==null?"?":allocB.getClass().getSimpleName()).append(")");
        sb.append(" allocDomFree=").append(allocB!=null && fb!=null && dominates(allocB, fb));
        sb.append(" freeB=").append(fb==null?-1:fb._nid).append("(").append(fb==null?"?":fb.getClass().getSimpleName()).append(")");
        sb.append(" ptr=").append(ptr==null?-1:ptr._nid).append("(").append(ptr==null?"?":ptr.getClass().getSimpleName()).append(")");
        CFGNode defP = ptr==null ? null : defBlock(ptr);
        sb.append(" ptrDefB=").append(defP==null?-1:defP._nid).append("(").append(defP==null?"?":defP.getClass().getSimpleName()).append(")");
        sb.append(" ptrDomFree=").append(defP!=null && fb!=null && dominatesOrEntry(defP, fb));
        if( ptr instanceof PhiNode phi ) {
            sb.append(" ptrPhiIns=[");
            for( int i=1; i<phi.nIns(); i++ ) {
                Node in = phi.in(i);
                CFGNode ib = in==null ? null : cfgOf(in);
                sb.append(i).append(":").append(in==null?-1:in._nid).append("@").append(ib==null?-1:ib._nid).append(" ");
            }
            sb.append("]");
        }
        sb.append(" mem=").append(mem==null?-1:mem._nid).append("(").append(mem==null?"?":mem.getClass().getSimpleName()).append(")");
        CFGNode defM = mem==null ? null : defBlock(mem);
        sb.append(" memDefB=").append(defM==null?-1:defM._nid).append("(").append(defM==null?"?":defM.getClass().getSimpleName()).append(")");
        sb.append(" memDomFree=").append(defM!=null && fb!=null && dominatesOrEntry(defM, fb));
        // Candidate replacement pointers: Phis the ptr flows into, with
        // their blocks and points-to sets; and the use nodes of the ptr.
        // Iterative (flowsInto recurses forever on cyclic loop Phis).
        if( ptr!=null ) {
            Set<Node> flowSet = new HashSet<>(List.of(ptr));
            Deque<Node> work = new ArrayDeque<>(List.of(ptr));
            while( !work.isEmpty() ) {
                Node x = work.pop();
                for( Node o : x._outputs ) {
                    if( o instanceof PhiNode && !(o instanceof MemPhiNode) && flowSet.add(o) )
                        work.add(o);
                }
            }
            for( Node n : _all ) {
                if( n instanceof PhiNode phi && !(phi instanceof MemPhiNode) && flowSet.contains(phi) && phi!=ptr ) {
                    PointsTo.Points p = _code._allocation._pointsTo.getPts(phi);
                    CFGNode pb = cfgOf(phi);
                    sb.append(" phiFlow=#").append(phi._nid).append("@").append(pb==null?-1:pb._nid)
                      .append(" pts=").append(p==null?"null":p._sites.stream().map(x -> "#"+x._node._nid).toList())
                      .append(" unk=").append(p==null?"?":p._unknown);
                }
            }
            for( Node n : _all ) {
                Node op = ptrOperand(n, site);
                if( op!=null && flowSet.contains(op) ) {
                    CFGNode ub = cfgOf(n);
                    sb.append(" use=").append(n.getClass().getSimpleName()).append("#").append(n._nid)
                      .append("@").append(ub==null?-1:ub._nid).append(" op=#").append(op._nid);
                }
            }
        }
        System.err.println(sb);
    }

    private boolean placeable(SiteRecord rec, CpaFree.Decision d, String edgeText,
                              Node ptr, Node mem, Node ctrlNode, NewNode nnn) {
        CFGNode fb = ctrlNode instanceof CFGNode c ? headOf(c) : null;
        CFGNode defP = ptr==null ? null : defBlock(ptr);
        CFGNode defM = mem==null ? null : defBlock(mem);
        if( fb!=null && defP!=null && dominatesOrEntry(defP, fb)
            && (defM==null || dominatesOrEntry(defM, fb)) ) return true;
        domDiag(nnn, edgeText, ptr, mem, fb, rec.site);
        rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
            "free not placeable here: pointer/mem def does not dominate free block"
            + " (free#" + (fb==null ? -1 : fb._nid)
            + " ptrDef#" + (defP==null ? -1 : defP._nid)
            + " memDef#" + (defM==null ? -1 : defM._nid) + ")", null));
        return false;
    }

    private void insertOnEdge(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                              CpaFree.Decision d, CFGNode c, CFGNode s, String edgeText, Node ptr) {
        Stats.insertOnEdgeCalls++;
        Node M = s==null ? null : memAtEdge(c, s);
        if( s!=null && M==null ) {
            rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                "no mem value found at edge", null));
            return;
        }
        CFGNode S;            // successor block (dominance root for mem rewiring)
        CFGNode afterBlock;   // block after the free (double-free DFS start)
        FreeNode free;
        CallEndNode cend;
        CProjNode ctrlOut;
        ProjNode memOut;
        if( s==null ) {
            // "from->end": free before the block's terminal Return.
            CFGNode B = headOf(c);
            Node term = c instanceof ReturnNode ? c : null;
            if( term==null ) {
                for( Node o : B._outputs )
                    if( o instanceof ReturnNode ret && funOf(ret)==funOf(c) ) { term = ret; break; }
            }
            if( term==null ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "no terminal Return in block", null));
                return;
            }
            M = term.in(1);
            if( !placeable(rec, d, edgeText, ptr, M, ctrlFor(B), nnn) ) return;
            free = new FreeNode(nnn, ctrlFor(B), M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            term.setDef(0, ctrlOut);
            S = B; afterBlock = headOf((CFGNode)term);
        } else if( s instanceof RegionNode r ) {
            CFGNode B = c.blockHead() ? c : headOf(c);
            int ridx = -1;
            for( int i=0; i<r.nIns(); i++ ) if( r.in(i)==c ) { ridx = i; break; }
            if( ridx<0 ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "Region has no input equal to the edge source", null));
                return;
            }
            if( !placeable(rec, d, edgeText, ptr, M, ctrlFor(B), nnn) ) return;
            free = new FreeNode(nnn, ctrlFor(B), M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            r.setDef(ridx, ctrlOut);
            // The Region's own MemPhi inputs for this predecessor are the
            // edge's mem: they now flow through the free.
            for( Node o : new ArrayList<>(r._outputs) ) {
                if( o instanceof MemPhiNode phi ) {
                    for( int i=1; i<phi.nIns(); i++ )
                        if( r.in(i)==c && phi.in(i)==M ) phi.setDef(i, memOut);
                }
            }
            S = r; afterBlock = r;
        } else if( s.in(0)==c && c.blockHead() && !(c instanceof CallEndNode) ) {
            // A CallEnd is a blockHead but tuple-typed: it falls through
            // to the next branch, where the free goes after its CProj.
            if( !placeable(rec, d, edgeText, ptr, M, ctrlFor(c), nnn) ) return;
            free = new FreeNode(nnn, ctrlFor(c), M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            s.setDef(0, ctrlOut);
            S = headOf(s); afterBlock = S;
        } else if( s.in(0)==c ) {
            // If -> CProj or Call -> CallEnd: free at the start of s's block.
            // The free's ctrl is s, or s's CProj if s is a CallEnd (a
            // CallEnd is tuple-typed and cannot be a call's ctrl input);
            // T is the successor of that ctrl, and takes the free's ctrlOut.
            Node fc = ctrlFor(s);
            // T is resolved BEFORE the free is created, so uctrl() can
            // return an earlier free (chaining: the new free goes before
            // it, its ctrl input is a genuine control edge) but never the
            // new free itself. A CProj/CallEnd can never be T here: T's
            // in(0) is fc, and fc is a CProj or s, never the tuple/call a
            // projection or CallEnd is defined by.
            CFGNode T = ((CFGNode)fc).uctrl();
            if( T==null ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "successor block has no control successor", null));
                return;
            }
            if( !placeable(rec, d, edgeText, ptr, M, fc, nnn) ) return;
            free = new FreeNode(nnn, fc, M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            boolean rewired = false;
            if( T instanceof RegionNode tr ) {
                for( int i=0; i<tr.nIns(); i++ )
                    if( tr.in(i)==fc ) { tr.setDef(i, ctrlOut); rewired = true; }
            } else if( T.nIns()>0 && T.in(0)==fc ) {
                T.setDef(0, ctrlOut); rewired = true;
            }
            if( !rewired ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "successor's successor does not take s as ctrl", null));
                return;
            }
            S = headOf(s); afterBlock = headOf(T);
        } else {
            rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                "successor ctrl input is not the edge source (s.in(0)#"+(s.nIns()>0 && s.in(0)!=null ? s.in(0)._nid : -1)+")", null));
            return;
        }
        int nrew = rewireMem(M, memOut, S, free);
        rec.frees.add(new InsertedFree(d, free, ptr, edgeText, "INSERTED",
            "mem=#"+M._nid+" rewired "+nrew+" uses", afterBlock));
    }

    /** Free at the end of block B, freeing pointer {@code ptr} with mem
     *  {@code M}: the fallback for a value never used in its function
     *  (a dead allocation, or a dead call result). B's control successor
     *  takes the free's ctrl output. */
    private void insertAtBlockEnd(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                  CpaFree.Decision d, CFGNode B, Node M, Node ptr, String label) {
        if( B==null ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "no block for value", null));
            return;
        }
        // Successors are resolved BEFORE the free is created: once it is
        // linked, a plain uctrl() can return the free itself as "the
        // successor", and rewiring that closes a self-cycle (free ->
        // ctrlOut -> CProj -> free). An earlier free as successor is
        // fine -- rewiring its ctrl input chains the new free before it.
        CFGNode S0 = B.uctrl();
        if( S0==null ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "block has no control successor", null));
            return;
        }
        Node freeCtrl = ctrlFor(B);
        // S0 can be the very CProj that is the free's ctrl input: B is a
        // CallEnd, whose unique control successor is its CProj 0, and
        // ctrlFor(B) returns that CProj. S0.in(0) is then the projection's
        // definition (the CallEnd), not a control edge from B -- rewiring
        // it to ctrlOut destroys the projection and closes a ctrl cycle
        // (free -> ctrlOut -> CProj -> free), which later blows up as a
        // StackOverflowError in CFGNode.idepth during GCM. Advance past
        // the CProj: the free executes after the call, and the block after
        // the CProj is the free's true successor; its ctrl edge (which is
        // S0) takes ctrlOut.
        CFGNode succ = S0;
        Node succCtrl = B;
        if( succ == freeCtrl ) {
            succ = S0.uctrl();
            succCtrl = S0;
            if( succ==null ) {
                rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                    "successor block has no control successor", null));
                return;
            }
        }
        if( !placeable(rec, d, label, ptr, M, freeCtrl, nnn) ) return;
        FreeNode free = new FreeNode(nnn, freeCtrl, M, ptr).init();
        CallEndNode cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
        CProjNode ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
        ProjNode memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
        boolean rewired = false;
        if( succ instanceof RegionNode r0 ) {
            for( int i=0; i<r0.nIns(); i++ )
                if( r0.in(i)==succCtrl ) { r0.setDef(i, ctrlOut); rewired = true; }
        } else if( succ.nIns()>0 && succ.in(0)==succCtrl ) {
            succ.setDef(0, ctrlOut); rewired = true;
        }
        if( !rewired ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "successor ctrl input is not the block", null));
            return;
        }
        int nrew = rewireMem(M, memOut, headOf(succ), free);
        rec.frees.add(new InsertedFree(d, free, ptr, label, "INSERTED",
            "unused value; mem=#"+M._nid+" rewired "+nrew+" uses", headOf(succ)));
    }

    // ---- totality checker --------------------------------------------

    private TotalityResult checkTotality() {
        // Rebuild the CFG over the transformed graph.
        _all.clear(); _cfg.clear(); _byNid.clear();
        collect();
        _succ.clear(); _pred.clear();
        buildCFG();
        TotalityResult t = new TotalityResult();
        Map<CFGNode,Set<PointsTo.Site>> may = _cpa.mayUse();
        for( SiteRecord rec : _sites ) {
            String label = "new#"+rec.decision.site._nid;
            NewNode nnn = (NewNode)rec.decision.site;
            CFGNode allocBlock = cfgOf(nnn);
            if( allocBlock==null ) { t.fail(label, "LEAK: no block for allocation"); continue; }
            // Factory-returned site: checked per call-result value, not
            // from the allocation (the factory Return is a transfer).
            if( rec.factoryReturned ) { checkFactorySite(rec, t, label); continue; }
            // Covering events for this site.
            Set<CFGNode> freeBlocks = new HashSet<>();
            List<FreeNode> frees = new ArrayList<>();
            for( InsertedFree f : rec.frees ) {
                if( f.status.equals("INSERTED") && f.free!=null ) {
                    frees.add(f.free);
                    freeBlocks.add(headOf(cfgOf(f.free)));
                }
            }
            Set<CFGNode> reclaimBlocks = rec.reclamation==null ? Set.of() : new HashSet<>(rec.reclamation);
            boolean crossFunReclaim = "REFINED".equals(rec.status) && rec.reclamation!=null
                && rec.reclamation.isEmpty() && rec.reclamationNote!=null
                && rec.reclamationNote.contains("cross-function");

            // (0) Loop-instance rule: an allocation inside a loop whose
            // frees are all outside the loop frees only the last
            // instance; earlier instances leak. A region reclamation
            // covers all instances in the region, so it is exempt.
            boolean freeInSameLoop = false;
            for( FreeNode f : frees ) {
                CFGNode fb = cfgOf(f);
                if( fb!=null && inLoop(fb) && reaches(fb, allocBlock) ) { freeInSameLoop = true; break; }
            }
            if( inLoop(allocBlock) && !freeBlocks.isEmpty() && reclaimBlocks.isEmpty() && !freeInSameLoop ) {
                t.fail(label, "LOOP-INSTANCE: allocation in a loop but all frees are outside it; only the last instance is freed, earlier instances leak (needs recency / region)");
                continue;
            }

            // (1) Coverage: is an exit reachable from the allocation
            // without passing a covering free / reclamation?
            String leak = coverageLeak(allocBlock, freeBlocks, reclaimBlocks, rec.decision.site);
            if( leak!=null ) {
                if( "UNSUPPORTED".equals(rec.status) || "FREE_AT_DEL".equals(rec.status) || "SKIPPED".equals(rec.status) ) {
                    t.perSite.put(label, "LEAK ("+rec.status+"; "+leak+")");
                    t.failures.add(label+": LEAK ("+rec.status+"; "+leak+")");
                    t.ok = false;
                } else {
                    t.fail(label, "LEAK: exit reachable without free/reclamation ("+leak+")");
                }
                continue;
            }
            if( crossFunReclaim ) {
                t.perSite.put(label, "UNCHECKED (REFINED, caller-frame reclamation not verifiable in this function)");
                continue;
            }
            // (2) No free before the last may-use: every inserted free
            // must sit on a frontier edge (may-use false at the successor).
            boolean badUse = false;
            for( InsertedFree f : rec.frees ) {
                if( !f.status.equals("INSERTED") ) continue;
                if( f.afterBlock!=null && may!=null && rec.site!=null
                    && may.getOrDefault(f.afterBlock, Set.of()).contains(rec.site) ) {
                    t.fail(label, "FREE-BEFORE-USE: may-use still true after free at edge "+f.edge);
                    badUse = true;
                    break;
                }
            }
            if( badUse ) continue;
            // (3) No double free on any path: from a free's after-block,
            // another free of the same site is reachable only after a
            // fresh allocation of the site.
            for( InsertedFree f : rec.frees ) {
                if( !f.status.equals("INSERTED") || f.free==null || f.afterBlock==null ) continue;
                if( doubleFreeReachable(f.afterBlock, allocBlock, freeBlocks, nnn) ) {
                    t.fail(label, "DOUBLE-FREE: second free of this site reachable after free at edge "+f.edge+" without a fresh allocation");
                    break;
                }
            }
            if( !t.perSite.containsKey(label) )
                t.pass(label, "TOTAL ("+rec.status+", "+frees.size()+" free(s)"
                    + (reclaimBlocks.isEmpty() ? "" : ", reclaimed at "+reclaimBlocks.size()+" boundary block(s)") + ")");
        }
        return t;
    }

    /** Totality for a factory-returned site, checked per call-result
     *  value: every path from the value's definition (the call) to its
     *  function's exit must pass through a free of THAT value. The
     *  factory's own Return is a transfer, not a leak: a path that
     *  reaches a Return returning the value hands the object to the
     *  caller, where the caller's own call-result value is checked
     *  separately. Guard: if every value of the site transferred and
     *  none was freed anywhere, the transfer chain never terminates
     *  in a free -- fail rather than silently pass. (A cyclic transfer
     *  chain, e.g. a recursive factory, would still slip past this
     *  guard; that case is not present in TicTacToe/sys and is called
     *  out in the port notes.) */
    private void checkFactorySite(SiteRecord rec, TotalityResult t, String label) {
        List<Node> transferred = new ArrayList<>();
        for( Node v : rec.callResultValues ) {
            CFGNode defBlock = cfgOf(v);
            FunNode vfun = defBlock==null ? null : funOf(defBlock);
            if( defBlock==null || vfun==null ) {
                t.fail(label, "LEAK: no definition block for call-result value #"+v._nid);
                return;
            }
            Set<CFGNode> vFreeBlocks = new HashSet<>();
            List<InsertedFree> vFrees = new ArrayList<>();
            for( InsertedFree f : rec.frees ) {
                if( f.status.equals("INSERTED") && f.free!=null && f.ptr==v ) {
                    vFrees.add(f);
                    vFreeBlocks.add(headOf(cfgOf(f.free)));
                }
            }
            List<CFGNode> leaks = coverageLeakNodes(defBlock, vFreeBlocks, Set.of(), rec.decision.site);
            if( !leaks.isEmpty() ) {
                boolean allTransfer = leaks.stream().allMatch(b ->
                    b instanceof ReturnNode ret && ret.in(2)!=null && flowsInto(v, ret.in(2)));
                if( allTransfer ) {
                    transferred.add(v);
                    continue;
                }
                CFGNode leakBlock2 = leaks.stream().filter(b ->
                    !(b instanceof ReturnNode ret && ret.in(2)!=null && flowsInto(v, ret.in(2))))
                    .findFirst().orElse(leaks.get(0));
                t.fail(label, "LEAK: call-result value #"+v._nid+" reaches exit without a free ("
                    + (leakBlock2 instanceof ReturnNode ? "Return#"+leakBlock2._nid : leakBlock2.getClass().getSimpleName()+"#"+leakBlock2._nid) + ")");
                return;
            }
            Map<CFGNode,Boolean> vmay = mayUseForValue(v);
            for( InsertedFree f : vFrees ) {
                if( f.afterBlock!=null && vmay.getOrDefault(f.afterBlock, false) ) {
                    // Name the use(s) reachable from the free's after-block.
                    StringBuilder ub = new StringBuilder();
                    for( Node n : _all ) {
                        Node op = ptrOperand(n, rec.site);
                        if( op==null || !flowsInto(v, op) ) continue;
                        CFGNode at = cfgOf(n);
                        if( at!=null && reaches(f.afterBlock, at) )
                            ub.append(" ").append(n.getClass().getSimpleName()).append("#").append(n._nid)
                              .append("@").append(at._nid).append("(op#").append(op._nid).append(")");
                        if( n instanceof CallNode call && call.cend()!=null ) {
                            CFGNode ce = call.cend();
                            if( ce!=null && reaches(f.afterBlock, ce) )
                                ub.append(" CallEnd#").append(ce._nid).append("(call#").append(n._nid).append(")");
                        }
                    }
                    t.fail(label, "FREE-BEFORE-USE: value #"+v._nid+" still may-be-used after free at edge "+f.edge
                        + " (afterBlock#"+f.afterBlock._nid+" inLoop="+inLoop(f.afterBlock)
                        + " defBlock#"+defBlock._nid+" inLoop="+inLoop(defBlock)
                        + " afterReachesDef="+reaches(f.afterBlock, defBlock)
                        + " defReachesAfter="+reaches(defBlock, f.afterBlock)
                        + " reachableUses:"+ub+")");
                    return;
                }
            }
            for( InsertedFree f : vFrees ) {
                if( f.afterBlock!=null && doubleFreeReachable(f.afterBlock, defBlock, vFreeBlocks, (NewNode)rec.decision.site) ) {
                    t.fail(label, "DOUBLE-FREE: value #"+v._nid+" freed twice after edge "+f.edge);
                    return;
                }
            }
        }
        rec.transferredValues.addAll(transferred);
        boolean anyFreed = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
        if( !transferred.isEmpty() && !anyFreed ) {
            t.fail(label, "LEAK: all call-result values transferred via Return, none freed anywhere (transfer chain never terminates in a free)");
            return;
        }
        t.pass(label, "TOTAL ("+rec.status+", factory-returned, "+rec.callResultValues.size()+" call-result value(s)"
            + (transferred.isEmpty() ? "" : ", "+transferred.size()+" transferred via Return") + ")");
    }

    /** Does call-result value v escape its function via a Return that
     *  returns it (directly or through a Phi)? Used to tell a genuine
     *  transfer apart from a value that is simply never used. */
    private boolean valueEscapes(Node v, FunNode vfun) {
        for( CFGNode c : _cfg ) {
            if( c instanceof ReturnNode ret && funOf(ret)==vfun
                && ret.in(2)!=null && flowsInto(v, ret.in(2)) ) return true;
        }
        return false;
    }

    /** BFS from the allocation block over the transformed CFG. A block
     *  containing a covering free/reclamation stops traversal; reaching
     *  an exit block (Return of the allocating function, Stop) is a leak.
     *  Returns every leaking exit block (a Return/Stop reached without
     *  passing a covering free), or an empty list if covered. */
    private List<CFGNode> coverageLeakNodes(CFGNode allocBlock, Set<CFGNode> freeBlocks,
                                            Set<CFGNode> reclaimBlocks, Node siteNode) {
        FunNode fun = funOf(allocBlock);
        Set<CFGNode> seen = new HashSet<>();
        List<CFGNode> leaks = new ArrayList<>();
        Deque<CFGNode> work = new ArrayDeque<>(List.of(allocBlock));
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            Stats.coverageVisits++;
            if( !seen.add(b) ) continue;
            if( freeBlocks.contains(b) || reclaimBlocks.contains(b) ) continue; // covered here
            if( b instanceof ReturnNode && funOf(b)==fun ) { leaks.add(b); continue; }
            if( b instanceof StopNode || b instanceof StopCUNode ) { leaks.add(b); continue; }
            for( CFGNode s : _succ.getOrDefault(b, List.of()) ) work.add(s);
        }
        return leaks;
    }

    /** First leaking exit block, or null if covered. */
    private CFGNode coverageLeakNode(CFGNode allocBlock, Set<CFGNode> freeBlocks,
                                     Set<CFGNode> reclaimBlocks, Node siteNode) {
        List<CFGNode> leaks = coverageLeakNodes(allocBlock, freeBlocks, reclaimBlocks, siteNode);
        return leaks.isEmpty() ? null : leaks.get(0);
    }

    /** Same as coverageLeakNode, formatted as a label. */
    private String coverageLeak(CFGNode allocBlock, Set<CFGNode> freeBlocks,
                                Set<CFGNode> reclaimBlocks, Node siteNode) {
        CFGNode b = coverageLeakNode(allocBlock, freeBlocks, reclaimBlocks, siteNode);
        return b==null ? null : (b instanceof ReturnNode ? "Return#"+b._nid : b.getClass().getSimpleName()+"#"+b._nid);
    }

    /** DFS from a free's after-block: is another free of the same site
     *  reachable without first passing the allocation again? */
    private boolean doubleFreeReachable(CFGNode start, CFGNode allocBlock, Set<CFGNode> freeBlocks, NewNode nnn) {
        record State(CFGNode b, boolean passedAlloc) {}
        Set<State> seen = new HashSet<>();
        Deque<State> work = new ArrayDeque<>(List.of(new State(start, false)));
        while( !work.isEmpty() ) {
            State st = work.pop();
            Stats.doubleFreeVisits++;
            if( !seen.add(st) ) continue;
            CFGNode b = st.b();
            boolean passed = st.passedAlloc() || b==allocBlock;
            if( !st.passedAlloc() && b!=start && freeBlocks.contains(b) ) return true;
            for( CFGNode s : _succ.getOrDefault(b, List.of()) )
                work.add(new State(s, passed));
        }
        return false;
    }

    // ---- driver ---------------------------------------------------------

    public static void main(String[] args) throws Exception {
        if( args.length < 1 ) {
            System.err.println("usage: CpaFreeInsert <program.smp> [arg] [sysdir] [mode: 1|2|both]");
            System.exit(2);
        }
        String src = Files.readString(Path.of(args[0]));
        long arg = args.length > 1 ? Long.parseLong(args[1]) : 42;
        String sysdir = args.length > 2 ? args[2] : null;
        int mode = 0; // both
        if( args.length > 3 ) mode = args[3].equals("both") ? 0 : Integer.parseInt(args[3]);

        RunResult r1 = null, r2 = null;
        if( mode==0 || mode==MODE_HEAP_FREE ) r1 = runOne(src, arg, sysdir, MODE_HEAP_FREE);
        if( mode==0 || mode==MODE_STACK_REGION ) r2 = runOne(src, arg, sysdir, MODE_STACK_REGION);

        if( r1!=null && r2!=null ) {
            System.out.println("\n== mode comparison ==");
            System.out.println("mode 1 Eval2 = " + fmtEval(r1) + "   mode 2 Eval2 = " + fmtEval(r2)
                + "   outputs match: " + Objects.equals(fmtEval(r1), fmtEval(r2)));
            System.out.println("mode 1 FreeNodes = " + r1.freeCount + "   mode 2 FreeNodes = " + r2.freeCount
                + "   strictly fewer in mode 2: " + (r2.freeCount < r1.freeCount));
            System.out.println("mode 1 totality ok: " + r1.totality.ok + "   mode 2 totality ok: " + r2.totality.ok);
        }
    }

    private static String fmtEval(RunResult r) {
        return r.evalError!=null ? "ERR:"+r.evalError : String.valueOf(r.evalResult);
    }

    private static RunResult runOne(String src, long arg, String sysdir, int mode) throws Exception {
        CodeGen code;
        if( sysdir!=null ) {
            code = new CodeGen(sysdir, "/tmp/cpa-out", null, "Main", src, 123, true, TypeInteger.BOT);
        } else {
            code = new CodeGen(src);
        }
        code.driver(CodeGen.Phase.Allocation);
        if( !code._allocation._pointsTo.verify() ) System.err.println("WARNING: PointsTo did not verify");
        RunResult r = run(code, mode);
        System.out.println("\n== mode " + mode + (mode==MODE_HEAP_FREE ? " (heap + free)" : " (stack/region refinement)") + " ==");
        System.out.println("site           type             decision         region       uses frontier | reason");
        for( CpaFree.Decision d : r.decisions ) System.out.println(d);
        if( r.decisions.isEmpty() ) System.out.println("(no NewNode allocation sites)");
        for( SiteRecord s : r.sites ) {
            System.out.println("  " + s.decision.site._nid + " " + s.status
                + (s.reclamationNote!=null ? " -- " + s.reclamationNote : ""));
            for( InsertedFree f : s.frees ) System.out.println("    " + f);
        }
        System.out.println("FreeNodes in graph: " + r.freeCount
            + " | heap+free sites: " + r.heapSites + " | refined: " + r.refinedSites
            + " | unsupported: " + r.unsupportedSites + " | skipped: " + r.skippedSites
            + " | transferred: " + r.transferredSites);
        System.out.println("totality ok: " + r.totality.ok);
        for( String f : r.totality.failures ) System.out.println("  FAIL " + f);
        for( var e : r.totality.perSite.entrySet() )
            if( !e.getValue().startsWith("TOTAL") ) System.out.println("  " + e.getKey() + " " + e.getValue());
        // Runtime check: drive to TypeCheck and interpret.
        try {
            long t0 = System.currentTimeMillis();
            code.driver(CodeGen.Phase.TypeCheck);
            long tTC = System.currentTimeMillis()-t0;
            t0 = System.currentTimeMillis();
            r.evalResult = Eval2.eval(code, arg);
            long tEval = System.currentTimeMillis()-t0;
            if( CpaFree.Stats.on() )
                System.err.println("INSERT_STATS mode=" + mode + " ms typeCheck=" + tTC + " eval2=" + tEval);
            System.out.println("Eval2(arg=" + arg + ") = " + r.evalResult);
        } catch( UnsupportedOperationException e ) {
            r.evalError = e.getMessage();
            System.out.println("Eval2: " + e.getMessage());
        } catch( RuntimeException e ) {
            r.evalError = String.valueOf(e);
            System.out.println("Eval2 failed: " + e);
            e.printStackTrace(System.out);
        }
        return r;
    }
}
