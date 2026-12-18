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
 *  the whole program for one site), or (d) the site was decided RETAINED
 *  -- it escapes to an unknown/native/static retention boundary, so no
 *  free is inserted and totality reports a named RETAINED failure rather
 *  than passing on a speculative free, or (e) the site's only covering
 *  free is a shared free of a merged value credited to sites that can
 *  co-exist -- one runtime free cannot cover two objects, so totality
 *  reports a named SHARED-FREE failure (see auditSharedFrees), or (f)
 *  the site is an element of a residualized copies-in-container
 *  container: guarded frees under a synthesized counter==0 test at
 *  each abandonmentTransition, verified structurally as
 *  RESIDUALIZED-TOTAL (see residualizeContainers). No path
 *  may reach Stop/Return with a heap object still live and unfreed.
 *  The checker also verifies no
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
        public String detail;             // mem choice / reclamation / skip reason (mutable: CEGAR annotates OLD-instance frees)
        public final CFGNode afterBlock;  // block after the free (double-free DFS start)
        /** CEGAR: this free frees an OLD instance of a loop site (the
         *  loop-carried Phi value = the previous iteration's object),
         *  not the most-recent instance. The totality checker exempts
         *  it from the per-object FREE-BEFORE-USE / DOUBLE-FREE rules,
         *  which are stated per abstract site, not per instance. */
        public boolean oldInstance;
        /** Residualized copies-in-container guarded free (see
         *  residualizeContainers): credited to every element site of
         *  the container, fires per-instance under the counter==0
         *  test. Exempt from threadFreeMem/auditSharedFrees and from
         *  the path-coverage totality rules, which cannot see the
         *  counter; verified structurally instead. */
        public boolean residualized;
        /** Statement-level fallback: the last-use statement this free
         *  sits after (at the end of that statement's block). Null for
         *  edge frees. The totality checker's rule (2b) audits it
         *  against the pre-insertion CpaStmt order. */
        public Node afterStmt;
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
        public String status;             // INSERTED | REFINED | UNSUPPORTED | RETAINED | FREE_AT_DEL | SKIPPED | LEAK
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
        public int freeCount, heapSites, refinedSites, unsupportedSites, skippedSites, transferredSites, retainedSites, residualizedSites;
        /** Residualized container summaries (copies-in-container), empty when none fired. */
        public List<String> residualSummaries = List.of();
        /** CEGAR: counterexamples this run produced (see Counterexample),
         *  and which loop iteration produced this result (0 = baseline). */
        public List<Counterexample> counterexamples = List.of();
        public int cegarIteration;
        /** Edge-CEGAR: the ambiguity enumeration for this run
         *  (per-(site, frontier edge) classification; see
         *  CpaEdgeAmbiguity). Null only if detection did not run. */
        public CpaEdgeAmbiguity.AmbiguityReport ambiguity;
        /** Edge-CEGAR If-mem: case-4 edge mems supplied by the
         *  predecessor walk this run (how many no-mem edges the
         *  walk unblocked at the mem-lookup level; placeable() may
         *  still refuse some). */
        public int memWalkUnblocked;
        /** Edge-CEGAR phiJoin: per-run plan accounting (keys seen,
         *  applied, rejected by reason); null when no phiJoin key
         *  was active this run. */
        public String phiJoinSummary;
        /** Phi-predicate discovery (CEGAR phiPred): per-site
         *  predicates found this run, keyed by site nid (see
         *  CpaPhiPred). Discovery is informational for sites that
         *  need no refinement -- the predicate is printed -- and
         *  becomes a refinement key (Refinements.phiPred) only when
         *  a skipped frontier edge classifies NOT_USE under it.
         *  Null when no predicate was discovered this run. */
        public Map<Integer,CpaPhiPred.PhiPredicate> phiPredicates;
        public String phiPredSummary;
        /** Phi-predicate refinement candidates this run: site nids
         *  with a discovered predicate AND a SKIPPED frontier edge
         *  classifying NOT_USE under it (see
         *  discoverPhiPredicates). selectPhiPred turns these into
         *  Refinements.phiPred keys. */
        public Set<Integer> phiPredCandidates = Set.of();
        /** The CodeGen this result was computed on (the transformed
         *  graph), so the driver can TypeCheck/Eval2 the refined graph. */
        public CodeGen code;
        /** Graph output (driver `graph` flag only; null otherwise):
         *  detached Sea-of-Nodes snapshots from before analysis/
         *  insertion and after insertAll, for DOT rendering. On a
         *  CEGAR run these are the FINAL iteration's captures. */
        public CpaGraphDot.Capture graphBefore, graphAfter;
        /** C-listing output (driver `c` flag only; null otherwise):
         *  rendered pseudo-C from before analysis/insertion and
         *  after insertAll. On a CEGAR run these are the FINAL
         *  iteration's captures. */
        public CpaCListing.Capture cBefore, cAfter;
        /** Refinements active on the final iteration (CEGAR acc;
         *  empty for nocegar). Lets the C-listing fallback re-run
         *  insertion on a fresh CodeGen if scheduling the
         *  transformed graph fails. */
        public Refinements refs = new Refinements();
        /** Scheduled-order check verdict (CpaSchedCheck), filled by
         *  the driver after Eval2 on the final graph: violation
         *  texts, empty when clean. Null when scheduling the
         *  transformed graph failed (schedCheckNote says why) --
         *  the check is then unavailable, not passed. */
        public List<String> schedViolations;
        public String schedCheckNote;
        /** Site -> recorded use nodes, for the scheduled-order
         *  check (CpaFree.useNodes at insertion time). */
        public Map<PointsTo.Site,Set<Node>> useNodes = Map.of();
        RunResult(int mode, List<CpaFree.Decision> ds, List<SiteRecord> ss, TotalityResult t) {
            this.mode=mode; decisions=ds; sites=ss; totality=t;
        }
    }

    // ---- CEGAR -------------------------------------------------------
    //
    // Counterexample-guided abstraction refinement, targeted at the
    // failure classes the fixed-abstraction pass produces. The loop
    // lives in the driver (runCegar): run the pass, collect the
    // failures as counterexamples, apply a TARGETED refinement for
    // each failure class, re-run from scratch (fresh CodeGen each
    // iteration, so node ids are stable and refinements keyed by nid
    // stay valid). Bounded: at most MAX_CEGAR_ITERS iterations; the
    // loop stops early when totality is ok or when no refinement
    // applies to any remaining failure. No predicate abstraction, no
    // interpolation, no general framework -- just precision knobs,
    // each justified by a specific counterexample class:
    //
    //  CROSS_FUN (sites): the fixed pass inserts only on frontier
    //    edges in the allocating function. A site whose object is
    //    returned (directly, or stored into a field of a returned
    //    object, e.g. sys.aryu8._grow's backing buffer) has its
    //    frontier in its CALLERS, so it ends SKIPPED with "uses in
    //    own function but no in-function frontier edge".
    //    Refinement: allow frontier edges in the allocating function
    //    plus its transitive callers (via Return->CallEnd edges).
    //    Edges in callees stay excluded: a frontier edge in a callee
    //    is a use of a parameter, and the free belongs in the caller
    //    after the call returns. For a cross-function edge the
    //    pointer is looked up in the SUCCESSOR's function (the
    //    caller's value -- e.g. the field load of a buffer -- not
    //    the callee's Proj0), and a Return->CallEnd edge gets its
    //    own splice case (free at the start of the caller's block
    //    after the call, threaded through the call's mem output,
    //    freeing the returned object itself or a field load of it).
    //  VALUE_CROSS_FUN (call-result values): the same widening for
    //    frontierForValue, so a factory value whose uses escape its
    //    function gets its frontier in the callers instead of the
    //    blind "free right after the call" fallback (which is only
    //    taken, once refined, when the value is used nowhere at all).
    //  MEM_EDGE (site + edge): memAtEdge finds no mem value at a
    //    frontier edge. Refinement: use the mem value live at the
    //    END of the predecessor block (the sink of the block's mem
    //    chain: its last store/call/new mem producer, else the
    //    block's incoming mem). Stores produce memory in this IR,
    //    so the last producer IS the edge's mem version.
    //  OLD_FREE (sites): a LOOP-INSTANCE totality failure on an
    //    accumulating loop site. Refinement: split the loop site's
    //    abstract objects into most-recent (MR, freed post-loop as
    //    before) and older (OLD, freed once per iteration at the end
    //    of the loop body, freeing the loop-carried Phi value -- the
    //    previous instance). Sound only when the retaining reference
    //    fields are never loaded from the site (checked at
    //    application time); see insertOldFree.
    //  PHI_PRED (sites): a Phi at a join makes the may-use
    //    ambiguous -- the object is used under guard X on one side
    //    and guard Y on the other, so at the join the analysis
    //    cannot tell whether it is the last use (Allan's example).
    //    Refinement: discover the use predicate (the disjunction of
    //    the branch guards under which a use is reachable from the
    //    join; see CpaPhiPred), print it, and split the frontier
    //    edges into USE (free after the last use downstream) vs
    //    NOT_USE (free at the split point, with its mem supplied by
    //    the downstream-consumer lookup, memAtEdge case 5). Selected
    //    only when a SKIPPED frontier edge classifies NOT_USE under
    //    the predicate -- the predicate must say no use can happen
    //    through that edge. The mem lookup itself is gated on the
    //    key; the predicate discovery is informational and runs
    //    every iteration.
    //
    // Refinements never touch CpaFree's decisions: the analysis is
    // re-run identically each iteration, only the insertion's
    // precision knobs change. A site whose refinement does not apply
    // (e.g. no loop Phi found, or the field guard fails) is left
    // exactly as the baseline left it, and the loop terminates
    // because no FRESH refinement is produced for it.

    public static final int MAX_CEGAR_ITERS = 4;

    /** One failure of one run, in a form the loop can act on. */
    public record Counterexample(int siteNid, String kind, String detail) {}

    /** The precision knobs, accumulated across CEGAR iterations.
     *  Keyed by node id (stable across re-parses of the same source). */
    public static final class Refinements {
        /** Site nids allowed cross-function (caller) frontier edges. */
        public final Set<Integer> crossFun = new HashSet<>();
        /** Call-result value nids allowed cross-function frontiers. */
        public final Set<Integer> valueCrossFun = new HashSet<>();
        /** "siteNid:edgeText" edges allowed the end-of-block mem lookup. */
        public final Set<String> memEdges = new HashSet<>();
        /** Site nids allowed the OLD-instance per-iteration free. */
        public final Set<Integer> oldFree = new HashSet<>();
        /** Edge-CEGAR phiJoin: "siteNid:edgeText" arm edges refined to
         *  a free of the join Phi at the join's exit frontier edge
         *  (see applyPhiJoin). */
        public final Set<String> phiJoin = new HashSet<>();
        /** Phi-predicate (CEGAR phiPred): site nids whose frontier
         *  edges may use the downstream-consumer mem lookup
         *  (memAtEdge case 5). Selected only when predicate discovery
         *  (see CpaPhiPred) found a non-trivial use condition for the
         *  site's join Phi AND at least one of the site's skipped
         *  frontier edges classifies NOT_USE under it -- i.e. the
         *  predicate says no use can happen through that edge, so the
         *  free belongs at the split point. */
        public final Set<Integer> phiPred = new HashSet<>();
        public boolean isEmpty() {
            return crossFun.isEmpty() && valueCrossFun.isEmpty()
                && memEdges.isEmpty() && oldFree.isEmpty() && phiJoin.isEmpty() && phiPred.isEmpty();
        }
        /** Add all of `o`; true iff anything new was added. */
        public boolean addAll(Refinements o) {
            boolean fresh = false;
            fresh |= crossFun.addAll(o.crossFun);
            fresh |= valueCrossFun.addAll(o.valueCrossFun);
            fresh |= memEdges.addAll(o.memEdges);
            fresh |= oldFree.addAll(o.oldFree);
            fresh |= phiJoin.addAll(o.phiJoin);
            fresh |= phiPred.addAll(o.phiPred);
            return fresh;
        }
        @Override public String toString() {
            return "crossFun=" + crossFun + " valueCrossFun=" + valueCrossFun
                + " memEdges=" + memEdges + " oldFree=" + oldFree + " phiJoin=" + phiJoin + " phiPred=" + phiPred;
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
    /** CEGAR precision knobs active for this run (empty = baseline). */
    private final Refinements _refs;
    /** Direct callers per function (via Return->CallEnd edges in _succ),
     *  and its transitive closure. Built in run() after buildCFG(). */
    private final Map<FunNode,Set<FunNode>> _callers = new IdentityHashMap<>();
    private final Map<FunNode,Set<FunNode>> _callersTransitive = new IdentityHashMap<>();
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

    private CpaFreeInsert(CodeGen code, int mode, Refinements refs) {
        _code = code; _mode = mode; _refs = refs;
        _cpa = CpaFree.analyze(code);
    }

    /** Run one mode end to end (analysis + insertion + totality check) on
     *  a graph already driven to PointsTo. Does not drive further. */
    public static RunResult run(CodeGen code, int mode) {
        return run(code, mode, new Refinements());
    }

    /** Same, with CEGAR refinements active. */
    public static RunResult run(CodeGen code, int mode, Refinements refs) {
        return run(code, mode, refs, false);
    }

    /** Same, optionally capturing before/after graph snapshots for
     *  DOT output (driver `graph` flag). Capture is read-only and
     *  must not change any decision or count. */
    public static RunResult run(CodeGen code, int mode, Refinements refs, boolean graph) {
        CpaGraphDot.Capture graphBefore = graph
            ? CpaGraphDot.capture(code, "before free insertion (mode " + mode + ")") : null;
        long t0 = System.currentTimeMillis();
        CpaFreeInsert e = new CpaFreeInsert(code, mode, refs);
        long tAnalyze = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        e.collect();
        e.precomputeFun();
        e.buildCFG();
        e.buildCallers();
        e.buildBlockUseIndex();
        long tCollect = System.currentTimeMillis()-t0;
        t0 = System.currentTimeMillis();
        e.residualizeContainers();
        e.insertAll();
        e.threadFreeMem();
        // Shared-free audit on the insertion-time CFG views, before
        // checkTotality rebuilds them over the transformed graph.
        e.auditSharedFrees();
        CpaGraphDot.Capture graphAfter = graph
            ? CpaGraphDot.capture(code, "after free insertion (mode " + mode + ")") : null;
        long tInsert = System.currentTimeMillis()-t0;
        if( CpaFree.Stats.on() )
            System.err.println("INSERT_STATS mode=" + mode + " ms analyze=" + tAnalyze
                + " collect=" + tCollect + " insertAll=" + tInsert + " " + Stats.summary());
        // Edge-CEGAR detection runs on the pre-checkpoint state:
        // checkTotality() rebuilds _all/_cfg/_byNid, so the detector's
        // node table and _succ/_pred views must be read before it.
        CpaEdgeAmbiguity.AmbiguityReport ambiguity = e.detectAmbiguity();
        // Phi-predicate discovery runs in the same window, for the
        // same reason.
        Map<Integer,CpaPhiPred.PhiPredicate> phiPreds = e.discoverPhiPredicates();
        t0 = System.currentTimeMillis();
        TotalityResult t = e.checkTotality();
        long tCheck = System.currentTimeMillis()-t0;
        if( CpaFree.Stats.on() )
            System.err.println("INSERT_STATS mode=" + mode + " ms checkTotality=" + tCheck + " " + Stats.summary());
        RunResult r = new RunResult(mode, e._cpa.decisions(), e._sites, t);
        r.useNodes = e._cpa.useNodes();
        r.graphBefore = graphBefore;
        r.graphAfter = graphAfter;
        r.ambiguity = ambiguity;
        r.memWalkUnblocked = e._memWalkUnblocked;
        r.phiJoinSummary = e.phiJoinSummary();
        r.phiPredicates = phiPreds;
        r.phiPredSummary = e.phiPredSummary(phiPreds);
        r.phiPredCandidates = Set.copyOf(e._phiPredCandidates);
        r.freeCount = e.countFrees();
        r.residualSummaries = e._residualPlans.stream()
            .map(ResidualPlan::summary).toList();
        for( SiteRecord s : e._sites ) {
            switch( s.status ) {
            case "INSERTED" -> r.heapSites++;
            case "REFINED" -> r.refinedSites++;
            case "UNSUPPORTED" -> r.unsupportedSites++;
            case "RETAINED" -> r.retainedSites++;
            case "TRANSFERRED" -> r.transferredSites++;
            case "RESIDUALIZED" -> r.residualizedSites++;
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

    /** Direct callers per function, from Return->CallEnd edges in _succ:
     *  a Return in callee F whose successor is a CallEnd in caller G
     *  makes G a caller of F. (The CFG is whole-program here, so every
     *  call site is visible; a summary call's CallEnd is skipped by
     *  buildCFG, so summarized functions simply have no caller edges.) */
    private void buildCallers() {
        for( CFGNode c : _cfg ) {
            if( !(c instanceof ReturnNode) ) continue;
            FunNode callee = funOf(c);
            if( callee==null ) continue;
            for( CFGNode s : _succ.getOrDefault(c, List.of()) ) {
                if( s instanceof CallEndNode ) {
                    FunNode caller = funOf(s);
                    if( caller!=null && caller!=callee )
                        _callers.computeIfAbsent(callee, k -> new HashSet<>()).add(caller);
                }
            }
        }
    }

    /** Transitive callers of F (F's callers, their callers, ...).
     *  Memoized; the call graph here is a DAG over FunNodes except for
     *  recursion, which the seen set handles. */
    private Set<FunNode> transitiveCallers(FunNode f) {
        Set<FunNode> memo = _callersTransitive.get(f);
        if( memo!=null ) return memo;
        Set<FunNode> out = new HashSet<>();
        Deque<FunNode> work = new ArrayDeque<>();
        Set<FunNode> seen = new HashSet<>();
        work.add(f);
        while( !work.isEmpty() ) {
            FunNode x = work.pop();
            if( !seen.add(x) ) continue;
            for( FunNode c : _callers.getOrDefault(x, Set.of()) )
                if( out.add(c) ) work.add(c);
        }
        _callersTransitive.put(f, out);
        return out;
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

    // Shared-free accounting, per OBJECT not per site. The pointer
    // ptrForEdge hands insertion is the nearest use operand, and
    // context-insensitive points-to merges sites into it: in Cliff's
    // FreshArgumentsAndReturn both Boxes flow through pass/read, so
    // both sites' frontier pointer is the second read's argument,
    // whose points-to is {Box1, Box2} but which denotes Box2 alone at
    // runtime. Deduping on (value, edge) and crediting that one
    // FreeNode to both sites therefore leaked Box1 while totality
    // passed -- the old comment here claimed sharing sites denote
    // the same runtime object, which is exactly backwards when the
    // sites co-exist: distinct NewNodes that both executed are
    // distinct objects, and one free covers one of them.
    //
    // The dedup is still right when the sharing sites cannot
    // co-exist -- exclusive-branch Phi arms, or factory sites whose
    // one returned object is the call-result value -- because then
    // the merged value denotes the only object there is, and freeing
    // it once per site would be a multi-free. So insertion prefers
    // the site's OWN pointer (ownPtrIfMerged) whenever the merged
    // value is not needed to name the object, and auditSharedFrees
    // makes totality fail by name for the sharing that remains
    // unsound. Keyed by pointer value, then edge text ("from->to",
    // or "fallback@<block>" for the end-of-block fallback).
    private final Map<Node,Map<String,InsertedFree>> _sharedFrees = new IdentityHashMap<>();

    /** The site's own allocation pointer, when freeing the merged
     *  frontier value {@code ptr} would under-cover: ptr's points-to
     *  contains this site AND others (so at runtime ptr denotes at
     *  most one of those objects, not necessarily this site's), while
     *  the site's own Proj0 names this site's object exactly and
     *  dominates every candidate free block (so the object was
     *  definitely allocated on every path to the free, in the free's
     *  own function -- a factory site's Proj0 never dominates a
     *  caller free, and a branch allocation's Proj0 never dominates
     *  the join, which is what keeps the sound sharing cases shared).
     *  Timing needs no extra proof: the free point is this site's
     *  frontier, chosen because may-use of the site is false after
     *  it, whichever pointer names the object. Null when the merged
     *  value must be freed as-is. */
    private Node ownPtrIfMerged(PointsTo.Site site, NewNode nnn, Node ptr,
                                CFGNode... freeBlocks) {
        if( ptr==null ) return null;
        PointsTo.Points pts = _code._allocation._pointsTo.getPts(ptr);
        if( pts==null || !pts._sites.contains(site) || pts._sites.size()<2 )
            return null;
        Node own = ptrFor(nnn);
        if( own==ptr ) return null;
        PointsTo.Points ownPts = _code._allocation._pointsTo.getPts(own);
        if( ownPts==null || ownPts._sites.size()!=1
                || !ownPts._sites.contains(site) ) return null;
        CFGNode defOwn = defBlock(own);
        if( defOwn==null ) return null;
        for( CFGNode fb : freeBlocks ) {
            if( fb==null ) continue;
            if( funOf(defOwn)==null || funOf(defOwn)!=funOf(fb) ) return null;
            if( !dominates(defOwn, fb) ) return null;
        }
        return own;
    }

    /** Annotate records an own-pointer insertion just added, so the
     *  driver output shows why this site did not share the merged
     *  value's free. */
    private void noteOwnPtr(SiteRecord rec, int before, Node merged, Node own) {
        for( int i=before; i<rec.frees.size(); i++ ) {
            InsertedFree f = rec.frees.get(i);
            if( f.status.equals("INSERTED") && f.ptr==own )
                f.detail += " own-pointer free (merged value #"+merged._nid
                    + " points to several sites; one shared free of it"
                    + " would cover only one object)";
        }
    }

    // Statement-fallback gate tallies per site nid, recorded by
    // insertAfterLastUse: {in-function use blocks, gate-blocked,
    // null-ptr/mem}. The detector reads them for the LOOP_CARRIED
    // cause (a use reachable after the last use statement, via a
    // loop backedge, on every use block).
    private final Map<Integer,int[]> _stmtGate = new HashMap<>();

    private void insertSharedOnEdge(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                    CpaFree.Decision d, Edge e, Node ptr) {
        insertSharedOnEdge(rec, site, nnn, d, e, ptr, ADV_BUDGET);
    }

    private void insertSharedOnEdge(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                    CpaFree.Decision d, Edge e, Node ptr, int advBudget) {
        Node own = ownPtrIfMerged(site, nnn, ptr,
            e.from()==null ? null : headOf(e.from()),
            e.to()==null ? null : headOf(e.to()));
        Node merged = ptr;
        if( own!=null ) ptr = own;
        Map<String,InsertedFree> byEdge = _sharedFrees.computeIfAbsent(ptr, k -> new HashMap<>());
        InsertedFree shared = byEdge.get(e.text());
        if( shared!=null ) {
            rec.frees.add(new InsertedFree(d, shared.free, ptr, e.text(), "INSERTED",
                "shared free at edge "+e.text()+" (first inserted for this value)", shared.afterBlock));
            return;
        }
        int before = rec.frees.size();
        insertOnEdge(rec, site, nnn, d, e.from(), e.to(), e.text(), ptr, advBudget);
        if( own!=null ) noteOwnPtr(rec, before, merged, own);
        if( rec.frees.size()>before ) {
            InsertedFree added = rec.frees.get(rec.frees.size()-1);
            if( added.status.equals("INSERTED") ) byEdge.put(e.text(), added);
        }
    }

    private void insertSharedAtBlockEnd(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                        CpaFree.Decision d, CFGNode B, Node M, Node ptr, String label) {
        Node own = ownPtrIfMerged(site, nnn, ptr, B==null ? null : headOf(B));
        Node merged = ptr;
        if( own!=null ) ptr = own;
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
        if( own!=null ) noteOwnPtr(rec, before, merged, own);
        if( rec.frees.size()>before ) {
            InsertedFree added = rec.frees.get(rec.frees.size()-1);
            if( added.status.equals("INSERTED") ) byEdge.put(key, added);
        }
    }

    // ---- insertion ----------------------------------------------------

    // ---- residualization: copies-in-container counter checks --------
    //
    // Allan's copies-in-this-container theory, residualized. The
    // per-site frontier analysis cannot free the elements of a
    // container that is mutated in a loop (personarray.smp: random
    // overwrite-with-new vs copy-from-another-cell, print every step):
    // site-level may-use stays true through the whole loop, so no
    // overwrite store is ever a true->false frontier edge, and the
    // only frontier (the final print loop's exit) has no pointer that
    // names the survivors. The missing fact is per-INSTANCE
    // multiplicity in one container -- copiesInContainer, 0/1/many --
    // which is a runtime fact at each container mutation, not a
    // static fact at a CFG edge. So the pass residualizes the check
    // into the IR, exactly where the multiplicity changes:
    //
    //   copy-in of a fresh element:   p->copiesInContainer = 1;
    //   copy-in of a loaded element:  if (p) p->copiesInContainer++;
    //   abandonmentTransition (a store overwriting a cell, or the
    //   terminal traversal abandoning each cell after its last use):
    //       old = people[cell];
    //       if (old && --old->copiesInContainer == 0) free(old);
    //       people[cell] = incoming;
    //
    // Increment-before-decrement makes a self-copy (src == cell) a
    // no-op net, never a transient zero. The counter is a synthesized
    // i64 field appended to the element struct (same class alias as
    // the existing fields, so it rides the existing memory slice
    // discipline; allocation size grows by one word). Every guarded
    // free fires exactly once per object: the counter starts at 1,
    // counts the cells naming the object, and the transition that
    // takes it to 0 is by construction the destruction of the last
    // copy -- after it, no cell names the object, and (scoped
    // pattern, below) nothing else can name it either, so it can
    // never be used again and never freed twice. Survivors reach 0
    // in the terminal traversal, cell by cell; a survivor in k cells
    // is decremented k times and freed at the last one.
    //
    // SCOPE (why so narrow): this is the container pattern, not a
    // general multiplicity analysis. Detection requires, all in one
    // function: a fresh array container whose pointer is used only by
    // element stores/loads (and the length store); element sites of
    // one struct type whose fresh pointers flow only into container
    // stores (plus constructor-init wrappers); every container store
    // storing a fresh element, a container load (copy), or null;
    // every container load used only as a copy source or a guarded
    // scalar-field read (the print use) -- no element escapes to a
    // call, a return, another container, or a field; at least one
    // store in a loop (the abandonment that needs residualizing);
    // and a terminal traversal: a guarded container load in a loop
    // from which no container store is reachable (each cell copy is
    // abandoned after that read). Anything outside that shape is
    // left to the frontier analysis / region refinement exactly as
    // before -- in particular this must not fire on TicTacToe/sys,
    // where elements escape through calls. Mode 1 only: mode 2's
    // FRAME_REGION refinement already reclaims these sites at frame
    // exit (retention, not free-on-last-instance); residualization
    // is the mode-1 heap+free mechanism that makes the free exact.
    //
    // Memory threading: synthesized counter loads/stores are pinned
    // by control to the block they must execute in (the store's arm,
    // the guard arm, the merge), take the function's bulk mem parm
    // (alias 1, so the store alias assert holds for the class alias),
    // and the guarded FreeNode takes the counter store as its mem
    // input, ordering free after decrement. The cell store's control
    // moves to the transition's merge Region, so it executes after
    // the old-occupant load and the guarded free. Slice Phis are not
    // rewired: the counter shares the element class alias, whose
    // slice type already reads i64, and every counter access is
    // control-pinned, so scheduling cannot move it across the
    // transition it belongs to. threadFreeMem/auditSharedFrees skip
    // residualized frees: their mem is already threaded by
    // construction, and one guarded free credited to several element
    // sites is the mechanism (it frees whichever site's instance hit
    // zero), not the shared-free unsoundness the audit names.
    //
    // Totality: the path-coverage checker cannot verify a guarded
    // free (coverage, free-before-use and double-free are all
    // per-instance counter facts, invisible per site), so
    // residualized sites get a named RESIDUALIZED-TOTAL verdict from
    // structural verification of the transition discipline (every
    // container store has its abandonmentTransition, every copy-in
    // its increment/init, a terminal traversal exists, guarded frees
    // match transitions+traversals) -- not a faked path-coverage
    // PASS. The runtime half of the evidence is Eval2: the counter
    // logic executes and the program result is unchanged.

    /** One detected container + its residualized transitions. */
    private static final class ResidualPlan {
        NewNode container;
        Node containerPtr;
        FunNode fun;
        String elemName;
        int alias;
        long counterOff;
        final List<NewNode> elementSites = new ArrayList<>();
        final List<FreeNode> guardedFrees = new ArrayList<>();
        final Map<FreeNode,CFGNode> mergeOf = new IdentityHashMap<>();
        int containerStores, freshIns, copyIns, abandonments, terminalTraversals;
        final List<LoadNode> terminalLoads = new ArrayList<>();
        String summary() {
            return "RESIDUALIZED container new#" + container._nid
                + " (" + elemName + " copiesInContainer): "
                + containerStores + " container store(s) ["
                + freshIns + " fresh copy-in (counter=1), "
                + copyIns + " copy copy-in (counter++)], "
                + abandonments + " abandonmentTransition(s) "
                + "(--old->copiesInContainer==0 ? free(old)), "
                + terminalTraversals + " terminal traversal(s), "
                + guardedFrees.size() + " guarded FreeNode(s) in graph; "
                + "element sites " + elementSites.stream()
                    .map(n -> "new#" + n._nid).toList();
        }
    }

    private final List<ResidualPlan> _residualPlans = new ArrayList<>();
    private final Map<Integer,ResidualPlan> _residualBySite = new HashMap<>();

    /** Detect container-multiplicity patterns and residualize the
     *  counter checks into the IR. Mode 1 only (see scope note). */
    private void residualizeContainers() {
        if( _mode != MODE_HEAP_FREE ) return;
        for( CpaFree.Decision d : _cpa.decisions() ) {
            if( !(d.site instanceof NewNode ary) || !ary._ts.isAry() ) continue;
            ResidualPlan plan = detectContainer(ary);
            if( plan==null ) continue;
            // One container per element struct name: the counter field
            // is appended to the struct, so a second container of the
            // same element type would double-count. Refuse, scoped.
            boolean clash = _residualPlans.stream()
                .anyMatch(p -> p.elemName.equals(plan.elemName));
            if( clash ) continue;
            applyResidualPlan(plan);
            _residualPlans.add(plan);
            for( NewNode e : plan.elementSites )
                _residualBySite.put(e._nid, plan);
        }
    }

    /** The scoped container pattern, or null. Detection only reads
     *  the graph; applyResidualPlan does the surgery. */
    private ResidualPlan detectContainer(NewNode ary) {
        Type elemT = ary._ts._fields[1]._t;
        if( !(elemT instanceof TypeMemPtr elemPtr) || elemPtr._obj.isAry() )
            return null;
        TypeStruct elem = elemPtr._obj;
        if( elem._fields.length==0 || elem.field("copiesInContainer")!=null )
            return null;
        // Counter offset arithmetic assumes word-sized fields and a
        // constant allocation size (personarray: one i64 field, 8).
        for( Field f : elem._fields )
            if( f._extern || !(f._t instanceof TypeInteger ti) || ti.log_size()!=3 )
                return null;
        CFGNode aryBlock = cfgOf(ary);
        FunNode fun = aryBlock==null ? null : funOf(aryBlock);
        if( fun==null ) return null;
        Node containerPtr = ptrFor(ary);

        List<StoreNode> stores = new ArrayList<>();
        List<LoadNode> loads = new ArrayList<>();
        for( Node n : _all ) {
            if( n instanceof StoreNode st && st.ptr()==containerPtr
                    && "[]".equals(st._name) ) stores.add(st);
            if( n instanceof LoadNode ld && ld.ptr()==containerPtr
                    && "[]".equals(ld._name) ) loads.add(ld);
        }
        if( stores.size()<2 || loads.isEmpty() ) return null;
        // Container pointer used only by element stores/loads, the
        // length store, and memory-join self inputs.
        for( Node u : containerPtr._outputs ) {
            if( stores.contains(u) || loads.contains(u) ) continue;
            if( u instanceof StoreNode st && "#".equals(st._name) ) continue;
            if( u instanceof MemJoinNode ) continue;
            return null;
        }
        // Element sites: decisions of the element struct in this
        // function, not retained/unsupported (an escaping element is
        // exactly what the counter cannot account for).
        ResidualPlan plan = new ResidualPlan();
        plan.container = ary; plan.containerPtr = containerPtr;
        plan.fun = fun; plan.elemName = elem._name;
        plan.alias = elem._fields[0]._alias;
        plan.counterOff = 8L * elem._fields.length;
        Map<Node,NewNode> freshPtr = new IdentityHashMap<>();
        for( CpaFree.Decision d : _cpa.decisions() ) {
            if( !(d.site instanceof NewNode e) || e._ts.isAry() ) continue;
            if( !e._ts._name.equals(elem._name) ) continue;
            CFGNode eb = cfgOf(e);
            if( eb==null || funOf(eb)!=fun ) return null;
            if( d.kind.equals("RETAINED") || d.kind.equals("UNSUPPORTED") )
                return null;
            if( !(e.in(1) instanceof ConstantNode sz)
                    || !(sz._type instanceof TypeInteger szi)
                    || !szi.isConstant() ) return null;
            plan.elementSites.add(e);
            freshPtr.put(ptrFor(e), e);
        }
        if( plan.elementSites.isEmpty() ) return null;
        // Fresh pointers flow only into container stores, constructor
        // wrappers, and memory-join self inputs.
        for( Node fp : freshPtr.keySet() )
            for( Node u : fp._outputs ) {
                if( stores.contains(u) || u instanceof ConstructNode
                        || u instanceof MemJoinNode ) continue;
                return null;
            }
        // Every store: fresh / copy-load / null, in this function,
        // control-pinned to a block whose unique successor takes it
        // as an input (the splice point for the transition diamond).
        boolean storeInLoop = false;
        Set<NewNode> freshSeen = Collections.newSetFromMap(new IdentityHashMap<>());
        for( StoreNode st : stores ) {
            if( !(st.in(0) instanceof CFGNode b) || !b.blockHead() ) return null;
            if( funOf(b)!=fun ) return null;
            if( spliceSuccessor(b)==null ) return null;
            if( inLoop(b) ) storeInLoop = true;
            Node v = st.val();
            if( freshPtr.containsKey(v) ) freshSeen.add(freshPtr.get(v));
            else if( loads.contains(v) ) {}
            else if( v!=null && v._type==Type.NIL ) {}
            else return null;
        }
        if( !storeInLoop || freshSeen.size()!=plan.elementSites.size() )
            return null;
        // Every load: copy source, or guarded scalar-field read.
        // Terminal traversal: guarded read in a loop, no container
        // store reachable from the load's block.
        int terminal = 0;
        for( LoadNode ld : loads ) {
            if( !(ld.in(0) instanceof CFGNode b) || funOf(b)!=fun )
                return null;
            boolean guardedRead = false;
            for( Node u : ld._outputs ) {
                if( stores.contains(u) ) continue;
                if( u instanceof IfNode ) continue;
                if( u instanceof GuardNode g ) {
                    if( !g._nonZero ) return null;
                    if( !(g.in(0) instanceof CFGNode arm) ) return null;
                    if( spliceSuccessor(arm)==null ) return null;
                    for( Node gu : g._outputs ) {
                        if( !(gu instanceof LoadNode fld)
                                || fld.ptr()!=g
                                || fld._type instanceof TypeMemPtr )
                            return null;
                    }
                    guardedRead = true;
                    continue;
                }
                return null;
            }
            if( guardedRead && inLoop(b) ) {
                boolean storeReachable = stores.stream().anyMatch(st ->
                    reaches(b, (CFGNode)st.in(0)));
                if( !storeReachable ) { terminal++; plan.terminalLoads.add(ld); }
            }
        }
        if( terminal==0 ) return null;
        plan.containerStores = stores.size();
        plan.terminalTraversals = terminal;
        // Stash the classified nodes for apply via thread-locals of
        // the plan: recomputed there from the same predicates.
        return plan;
    }

    /** Unique CFG successor of block b that takes b as a direct
     *  input -- the edge a transition diamond splices onto. */
    private CFGNode spliceSuccessor(CFGNode b) {
        List<CFGNode> succ = _succ.getOrDefault(b, List.of());
        if( succ.size()!=1 ) return null;
        CFGNode s = succ.get(0);
        for( int i=0; i<s.nIns(); i++ ) if( s.in(i)==b ) return s;
        return null;
    }

    /** Append the copiesInContainer field to every variant of the
     *  element struct reachable from node types (defined, init,
     *  array-element and guard views are distinct interned structs
     *  with one name; Eval2 alloc/load/store resolve the field by
     *  name against the variant on the pointer, so all must carry
     *  it). Existing field order is preserved, the alias is the
     *  class alias the existing fields already carry (so the cached
     *  alias set is unchanged), and allocation sizes grow by a word.
     *  This mutates interned types in place -- scoped to the
     *  residualized struct, after analysis, before TypeCheck/Eval2/
     *  scheduling; no phase after this point re-interns the struct
     *  by its old shape. */
    private void augmentElementStruct(ResidualPlan plan) {
        Set<Type> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Set<TypeStruct> variants = Collections.newSetFromMap(new IdentityHashMap<>());
        for( Node n : _all ) {
            collectStructVariants(n._type, plan.elemName, seen, variants);
            if( n instanceof NewNode nn )
                collectStructVariants(nn._ts, plan.elemName, seen, variants);
        }
        Type declared = com.seaofnodes.simple.parser.Parser.TYPES.get(plan.elemName);
        collectStructVariants(declared, plan.elemName, seen, variants);
        Field counter = Field.make("copiesInContainer",
            TypeInteger.BOT, plan.alias, false);
        for( TypeStruct ts : variants ) {
            if( ts.field("copiesInContainer")!=null ) continue;
            Field[] flds = Arrays.copyOf(ts._fields, ts._fields.length+1);
            flds[ts._fields.length] = counter;
            ts._fields = flds;
        }
        // Allocation size: one more word, for the element sites and
        // any constructor-body allocation of the same struct.
        for( Node n : _all ) {
            if( n instanceof NewNode nn && !nn._ts.isAry()
                    && nn._ts._name.equals(plan.elemName)
                    && nn.in(1) instanceof ConstantNode sz
                    && sz._type instanceof TypeInteger szi && szi.isConstant() )
                nn.setDef(1, _code.con(szi.value()+8));
        }
    }

    private void collectStructVariants(Type t, String name,
            Set<Type> seen, Set<TypeStruct> out) {
        if( t==null || !seen.add(t) ) return;
        if( t instanceof TypeStruct ts && name.equals(ts._name) ) out.add(ts);
        for( int i=0; i<t.nkids(); i++ )
            collectStructVariants(t.at(i), name, seen, out);
    }

    /** Bulk mem parm of the plan's function (alias 1). */
    private Node bulkMem(ResidualPlan plan) {
        for( Node o : plan.fun._outputs )
            if( o instanceof ParmNode p && p._type instanceof TypeMem tm
                    && tm._alias==1 ) return p;
        return null;
    }

    private Node counterLoad(ResidualPlan plan, Node ctrl, Node ptr) {
        return counterLoad(plan, ctrl, bulkMem(plan), ptr);
    }

    private Node counterLoad(ResidualPlan plan, Node ctrl, Node mem, Node ptr) {
        return new LoadNode(null, "copiesInContainer", plan.alias,
            ctrl, mem, ptr, _code.con(plan.counterOff)).init();
    }

    private Node counterStore(ResidualPlan plan, Node ctrl, Node ptr, Node val) {
        // init=true: the counter is a compiler-owned field, written
        // through whatever view (read-only guard, fresh pointer) the
        // transition holds; the source-level final/RO store check
        // does not apply to a field the source cannot name.
        // peephole, not init: idealize freezes the store width from
        // the declared field type (StoreNode.err asserts size>0
        // after FinalizeIR).
        return new StoreNode(null, "copiesInContainer", plan.alias,
            TypeInteger.BOT, ctrl, bulkMem(plan), ptr,
            _code.con(plan.counterOff), val, true).peephole();
    }

    /** A residualized guarded free under its counter==0 test. The
     *  free's mem is the counter store, so it is ordered after the
     *  decrement that authorized it. */
    private FreeNode residualizedCounterCheck(ResidualPlan plan,
            Node ctrl, Node mem, Node ptr, String note) {
        FreeNode free = new FreeNode(plan.elementSites.get(0), ctrl, mem, ptr).init();
        free._residualized = true;
        free._residualNote = note;
        CallEndNode cend = new CallEndNode(free,
            TypeRPC.constant(_code.rpc("free"))).init();
        CProjNode ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
        if( ctrl instanceof CFGNode c ) cend._ltree = ctrlOut._ltree = c._ltree;
        new ProjNode(cend, 1, ScopeNode.MEM0).init();
        plan.guardedFrees.add(free);
        return free;
    }

    /** Splice an If diamond between block b and its successor:
     *  b -> If(cond) -> trueArm / falseArm -> merge Region -> succ.
     *  Returns {trueArm, falseArm, merge}; the caller pins the true
     *  arm's work to trueArm and rewires succ's b input to merge
     *  (via finishDiamond, once the true arm's end control is known). */
    private CFGNode[] startDiamond(CFGNode b, Node cond) {
        IfNode iff = new IfNode(b, cond).init();
        CProjNode trueArm = new CProjNode(iff, 0, "True").init();
        CProjNode falseArm = new CProjNode(iff, 1, "False").init();
        RegionNode merge = new RegionNode(null,
            new Node[]{null, trueArm, falseArm}).init();
        // LoopTree already ran (Allocation is after it): synthesized
        // CFG nodes inherit the splice block's loop nesting, which is
        // where the diamond executes.
        iff._ltree = trueArm._ltree = falseArm._ltree = merge._ltree
            = b._ltree;
        return new CFGNode[]{trueArm, falseArm, merge};
    }

    /** Close a diamond: trueEnd (a free's ctrl-out, or the true arm
     *  itself) feeds the merge, and succ's input from b becomes the
     *  merge. When succ is null the caller chains another diamond
     *  off the merge instead. */
    private void finishDiamond(CFGNode b, CFGNode succ,
            CFGNode[] diamond, Node trueEnd) {
        RegionNode merge = (RegionNode)diamond[2];
        merge.setDef(1, trueEnd);
        if( succ!=null ) {
            boolean rewired = false;
            for( int i=0; i<succ.nIns(); i++ )
                if( succ.in(i)==b ) { succ.setDef(i, merge); rewired = true; }
            if( !rewired ) throw new IllegalStateException(
                "residualized diamond: successor #" + succ._nid
                + " has no input from block #" + b._nid);
        }
    }

    private Node freeCtrlOut(FreeNode free) {
        for( Node o : free.cend()._outputs )
            if( o instanceof CProjNode p && p._idx==0 ) return p;
        throw new IllegalStateException("residualized free has no ctrl out");
    }

    /** The abandonmentTransition for one container store: copy-in
     *  accounting for the incoming value, then decrement-and-maybe-
     *  free of the old occupant, then the store itself (its control
     *  moves to the final merge, after the guarded free). */
    private void residualizeStore(ResidualPlan plan, StoreNode st,
            Map<Node,NewNode> freshPtr, List<LoadNode> loads) {
        CFGNode b = (CFGNode)st.in(0);
        CFGNode succ = spliceSuccessor(b);
        Node incoming = st.val();
        CFGNode cur = b;
        Node decMem = bulkMem(plan);
        Node initStore = null;
        // Copy-in first: increment-before-decrement, so a self-copy
        // never transiently reaches zero.
        if( freshPtr.containsKey(incoming) ) {
            initStore = counterStore(plan, b, incoming, _code.con(1));
            plan.freshIns++;
        } else if( loads.contains(incoming) ) {
            CFGNode[] dia = startDiamond(cur, incoming);
            Node guard = new GuardNode(true, dia[0], incoming).init();
            Node cnt = counterLoad(plan, dia[0], guard);
            Node inc = new AddNode(cnt, _code.con(1), (byte)1).init();
            Node incStore = counterStore(plan, dia[0], guard, inc);
            finishDiamond(cur, null, dia, dia[0]);
            // Memory-chain the increment into the decrement load:
            // the MemPhi pins the increment store to its guard arm
            // (an unused store is never scheduled late, and its
            // value input then never computes -- Eval2 NPE), and
            // orders it before the decrement when src == cell.
            decMem = new MemPhiNode(ScopeNode.memName(plan.alias),
                plan.alias, dia[2], incStore, bulkMem(plan)).init();
            cur = dia[2];
            plan.copyIns++;
        }
        // Abandonment: load the old occupant (same offset expression
        // as the store, pre-store memory slice), decrement, free at
        // zero. Null old occupant (initial fill) skips both.
        Node old = new LoadNode(null, "[]", st._alias, cur, st.mem(),
            plan.containerPtr, st.off()).init();
        CFGNode[] dia = startDiamond(cur, old);
        // Anti-dependence edge (the GCM anti_dep idiom): the fresh
        // counter init must execute in b, before the transition;
        // without a use it is scheduled only by its ctrl slot and
        // can sink past the branch.
        if( initStore!=null ) dia[0].in(0).addDef(initStore);
        Node guard = new GuardNode(true, dia[0], old).init();
        Node cnt = counterLoad(plan, dia[0], decMem, guard);
        Node dec = new SubNode(cnt, _code.con(1), (byte)1).init();
        Node decStore = counterStore(plan, dia[0], guard, dec);
        Node isZero = new BoolNode.EQ(dec, _code.con(0), (byte)1).init();
        CFGNode[] freeDia = startDiamond(dia[0], isZero);
        // The decrement store must execute on BOTH arms of the
        // counter==0 test, not sink into the free arm (its only
        // other use is the free's mem input): anti-dependence edge
        // on the If (not the EQ: BoolNode.err checks every input).
        freeDia[0].in(0).addDef(decStore);
        FreeNode free = residualizedCounterCheck(plan, freeDia[0],
            decStore, guard,
            "copiesInContainer==0 at abandonmentTransition, container new#"
                + plan.container._nid);
        finishDiamond(dia[0], null, freeDia, freeCtrlOut(free));
        // succ's input is the store's original block b, not cur:
        // chained diamonds (copy-in increment, then abandonment)
        // hang off b, and the final merge replaces b's edge.
        finishDiamond(b, succ, dia, freeDia[2]);
        plan.mergeOf.put(free, dia[2]);
        plan.abandonments++;
        // The cell store executes after the transition.
        st.setDef(0, dia[2]);
    }

    /** Terminal traversal abandonment: after the guarded read of a
     *  cell, that cell's copy is abandoned -- decrement, free at
     *  zero. A survivor in k cells is freed at its last cell. */
    private void residualizeTerminal(ResidualPlan plan, LoadNode ld) {
        for( Node u : new ArrayList<>(ld._outputs) ) {
            if( !(u instanceof GuardNode g) ) continue;
            CFGNode arm = (CFGNode)g.in(0);
            CFGNode succ = spliceSuccessor(arm);
            // Pin the guarded field reads to the arm block: the
            // decrement/free diamond follows it, and a floating read
            // must not sink past the free (scheduled-order).
            for( Node gu : g._outputs )
                if( gu instanceof LoadNode fld && fld.in(0)==null )
                    fld.setDef(0, arm);
            Node cnt = counterLoad(plan, arm, g);
            Node dec = new SubNode(cnt, _code.con(1), (byte)1).init();
            Node decStore = counterStore(plan, arm, g, dec);
            Node isZero = new BoolNode.EQ(dec, _code.con(0), (byte)1).init();
            CFGNode[] dia = startDiamond(arm, isZero);
            // Decrement on both arms (see abandonmentTransition),
            // and the guarded reads before the branch: a floating
            // field load must not sink past the guarded free.
            dia[0].in(0).addDef(decStore);
            for( Node gu : g._outputs )
                if( gu instanceof LoadNode fld ) dia[0].in(0).addDef(fld);
            FreeNode free = residualizedCounterCheck(plan, dia[0],
                decStore, g,
                "copiesInContainer==0 at terminal traversal, container new#"
                    + plan.container._nid);
            finishDiamond(arm, succ, dia, freeCtrlOut(free));
            plan.mergeOf.put(free, dia[2]);
        }
    }

    private void applyResidualPlan(ResidualPlan plan) {
        augmentElementStruct(plan);
        List<StoreNode> stores = new ArrayList<>();
        List<LoadNode> loads = new ArrayList<>();
        Map<Node,NewNode> freshPtr = new IdentityHashMap<>();
        for( NewNode e : plan.elementSites ) freshPtr.put(ptrFor(e), e);
        for( Node n : _all ) {
            if( n instanceof StoreNode st && st.ptr()==plan.containerPtr
                    && "[]".equals(st._name) ) stores.add(st);
            if( n instanceof LoadNode ld && ld.ptr()==plan.containerPtr
                    && "[]".equals(ld._name) ) loads.add(ld);
        }
        stores.sort(Comparator.comparingInt(s -> s._nid));
        for( StoreNode st : stores )
            residualizeStore(plan, st, freshPtr, loads);
        // Terminal traversals were identified in detection, over
        // the pre-splice CFG.
        for( LoadNode ld : plan.terminalLoads )
            residualizeTerminal(plan, ld);
    }

    private void insertAll() {
        for( CpaFree.Decision d : _cpa.decisions() ) {
            if( !(d.site instanceof NewNode nnn) ) continue;
            long t0 = System.currentTimeMillis();
            PointsTo.Site site = findSite(nnn);
            SiteRecord rec = new SiteRecord(d, site);
            _sites.add(rec);
            if( site==null ) { rec.status="SKIPPED"; rec.reclamationNote="no PointsTo site"; continue; }
            ResidualPlan plan = _residualBySite.get(nnn._nid);
            if( plan!=null ) {
                rec.status = "RESIDUALIZED";
                rec.reclamationNote = plan.summary();
                for( FreeNode free : plan.guardedFrees ) {
                    InsertedFree f = new InsertedFree(d, free, free.in(2),
                        "residualized", "INSERTED",
                        "guarded free under copiesInContainer==0 ("
                            + free._residualNote + ")",
                        plan.mergeOf.get(free));
                    f.residualized = true;
                    rec.frees.add(f);
                }
                continue;
            }
            insertForSite(rec, site, nnn, d);
            if( CpaFree.Stats.on() )
                System.err.println("INSERT_SITE new#" + nnn._nid + " " + d.kind
                    + " frontierEdges=" + d.frontier.size()
                    + " ms=" + (System.currentTimeMillis()-t0) + " " + Stats.summary());
        }
    }

    /** Thread each inserted free into the memory chain of the uses
     *  it follows -- the anti-dependence half of free placement.
     *
     *  <p>Insertion gives the free a mem input M (the edge mem) and
     *  rewires downstream uses of M to its mem output (rewireMem,
     *  with the 76a4ca49 dominance guard). That orders the free
     *  against consumers of M, but memory in this IR is sliced by
     *  alias: a load of Box.n consumes a precise slice (Join#3),
     *  while the edge mem is typically a bulk MemPhi of a different
     *  slice. The free is then not a writer of the load's slice, so
     *  the load has no anti-dependence on it (MemOpNode.antiDeps
     *  only finds writers consuming the load's mem), and
     *  GlobalCodeMotion sinks the load into the after-free block --
     *  its Phi use-block follows the spliced Region input there.
     *  phiuse: free(b) in L252, t266=b->n in L377. Native code
     *  would be use-after-free; the totality checker cannot see it
     *  (CpaSchedCheck now can).
     *
     *  <p>Fix: the free's mem input becomes a MemJoin aggregating
     *  M (bulk, input 1) with the alias slices of the site's uses
     *  that execute before it -- a Load's mem slice, a Store's own
     *  mem output -- for uses whose block dominates the free's
     *  block (so the use runs on every path to the free, and the
     *  slice value is available there; the slice's def block must
     *  also dominate, the placeable() condition). The free is then
     *  a writer consuming each such slice: antiDeps(load) includes
     *  it, GCM raises the load's placement to the free's block, and
     *  within the block the free (a CFGNode) schedules last. A
     *  normal call gets this from the parser's bulk mem threading;
     *  a spliced free must rebuild it per alias.
     *
     *  <p>Downstream rewiring is unchanged: memOut still replaces
     *  M for the uses rewireMem already rewired, and the join is
     *  only an input-side aggregate. Uses on sibling branches
     *  (block does not dominate the free) are not aggregated --
     *  their slice may not be defined on the free's path, the same
     *  hazard the 76a4ca49 guard protects on the output side.
     *  Call uses are not aggregated either: a call's mem is bulk,
     *  and a frontier after the call already threads through its
     *  mem output via memAtEdge. */
    private void threadFreeMem() {
        // Unique frees -> sites sharing them (shared-free dedup).
        Map<FreeNode,List<SiteRecord>> byFree = new IdentityHashMap<>();
        Map<FreeNode,List<InsertedFree>> recsOf = new IdentityHashMap<>();
        for( SiteRecord rec : _sites )
            for( InsertedFree f : rec.frees )
                if( f.free!=null && !f.residualized ) {
                    byFree.computeIfAbsent(f.free, k -> new ArrayList<>()).add(rec);
                    recsOf.computeIfAbsent(f.free, k -> new ArrayList<>()).add(f);
                }
        for( var e : byFree.entrySet() ) {
            FreeNode free = e.getKey();
            if( !(free.in(0) instanceof CFGNode fc) ) continue;
            CFGNode fb = headOf(fc);
            Node M = free.in(1);
            if( fb==null || M==null ) continue;
            // alias -> candidate slice mem values to aggregate.
            Map<Integer,List<Node>> cand = new TreeMap<>();
            Set<Node> loadSlices = Collections.newSetFromMap(new IdentityHashMap<>());
            for( SiteRecord rec : e.getValue() ) {
                for( Node u : _cpa.useNodes().getOrDefault(rec.site, Set.of()) ) {
                    if( !(u instanceof MemOpNode mop) || mop._alias<=1 ) continue;
                    Node slice = mop._isLoad ? mop.mem() : mop;
                    if( slice==null || slice==M ) continue;
                    CFGNode ub = useBlock(mop);
                    if( ub==null || funOf(ub)!=funOf(fb) ) continue;
                    if( !dominates(ub, fb) ) continue;
                    CFGNode defS = defBlock(slice);
                    if( defS==null || !dominatesOrEntry(defS, fb) ) continue;
                    List<Node> l = cand.computeIfAbsent(mop._alias, k -> new ArrayList<>());
                    if( !l.contains(slice) ) l.add(slice);
                    if( mop._isLoad ) loadSlices.add(slice);
                }
            }
            // One entry per alias in a MemJoin, so pick per alias
            // the candidate that has every other candidate in its
            // input ancestry: aggregating it makes the free a
            // writer reachable from every candidate slice (phiuse
            // alias 3: the load slice Join#3 already aggregates
            // the constructor store, so it covers both; picking
            // the store instead left the load with no anti-dep).
            // When no candidate covers all, keep the one covering
            // the most; ties prefer a load's slice over a store's
            // output (the load is the use that sinks past the free;
            // phiuse alias 3 has two distinct constructor stores,
            // only one of them in the load slice's ancestry), then
            // deepest def block. The uncovered remainder is what
            // CpaSchedCheck then reports.
            Map<Integer,Node> slices = new TreeMap<>();
            for( var c : cand.entrySet() ) {
                Node best = null; int bestCover = -1;
                for( Node s : c.getValue() ) {
                    int cover = 0;
                    for( Node o : c.getValue() )
                        if( o==s || sliceAncestryContains(s, o) ) cover++;
                    CFGNode defS = defBlock(s), defB = best==null ? null : defBlock(best);
                    boolean better = cover > bestCover
                        || (cover==bestCover && loadSlices.contains(s)
                            && !loadSlices.contains(best))
                        || (cover==bestCover
                            && loadSlices.contains(s)==loadSlices.contains(best)
                            && defS!=null && defB!=null
                            && defS.idepth() > defB.idepth());
                    if( better ) { best = s; bestCover = cover; }
                }
                if( best!=null ) slices.put(c.getKey(), best);
            }
            if( System.getenv("CPA_DEBUG")!=null )
                System.err.println("CPA_DEBUG threadFreeMem free#"+free._nid+" fb=L"+fb._nid
                    +" M=#"+M._nid+" cand="+cand+" slices="+slices);
            if( slices.isEmpty() ) continue;
            MemJoinNode join = new MemJoinNode(free.in(0), M);
            for( var s : slices.entrySet() ) join.alias(s.getKey(), s.getValue());
            join.init();
            free.setDef(1, join);
            for( InsertedFree f : recsOf.get(free) )
                f.detail += " memThreaded aliases=" + slices.keySet()
                    + " join=#" + join._nid;
        }
    }

    /** Block a memory use executes in. cfgOf() is wrong for a
     *  load pinned only by its guard: its input BFS reaches Start
     *  through the mem slice before it reaches the guard's branch
     *  (phiuse LoadNode#266: cfgOf = Start#2, actual block the
     *  True arm L252). Walk the pointer operand through
     *  Guard/Construct/ReadOnly wrappers to its control first --
     *  the same assignment CpaCListing.blockOf makes -- and fall
     *  back to cfgOf. */
    private CFGNode useBlock(MemOpNode mop) {
        Node x = mop.ptr();
        Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        while( x!=null && seen.add(x) ) {
            if( x.nIns()>0 && x.in(0) instanceof CFGNode c
                    && !(c instanceof StartNode) ) return headOf(c);
            x = (x instanceof GuardNode || x instanceof ConstructNode
                 || x instanceof ReadOnlyNode) ? x.in(1) : null;
        }
        return cfgOf(mop);
    }

    /** Is `target` in the transitive input ancestry of mem value
     *  `slice`? Bounded BFS over inputs (mem values aggregate
     *  their predecessor versions as inputs: MemJoin entries,
     *  MemPhi arms, store mem input). */
    private boolean sliceAncestryContains(Node slice, Node target) {
        Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        Deque<Node> work = new ArrayDeque<>(List.of(slice));
        int budget = 4000;
        while( !work.isEmpty() && budget-- > 0 ) {
            Node x = work.pop();
            if( x==null || !seen.add(x) ) continue;
            if( x==target ) return true;
            for( int i=0; i<x.nIns(); i++ )
                if( x.in(i)!=null ) work.add(x.in(i));
        }
        return false;
    }

    // ---- edge-CEGAR ambiguity detection ------------------------------
    //
    // Runs on a completed run (after insertAll, before checkTotality
    // rebuilds the node table). For every (site, guarded-frontier
    // edge) pair it records RESOLVED (an INSERTED free exists for
    // that edge text, or the edge was refined-away by an applied
    // refinement) or AMBIGUOUS with one cause from
    // CpaEdgeAmbiguity.Cause -- see that class for the definition and
    // the precedence order. Factory-returned sites are excluded: their
    // frees are per call-result value, not per site frontier edge.
    // The detector reads the pre-insertion _succ/_pred views and the
    // _blockUse index; it never mutates the graph.

    /** Was this site's statement fallback gate-blocked on at least
     *  one use block -- i.e. a use of the site is reachable after
     *  its last use statement, via a loop backedge (the LOOP_CARRIED
     *  signal)? The gate is the statement fallback's
     *  useReachableAfterStmt check; a site with any gate-blocked
     *  block has loop-carried uses, so a block-end free would only
     *  free the last instance. */
    private boolean isLoopCarried(SiteRecord rec) {
        int[] g = _stmtGate.get(((NewNode)rec.decision.site)._nid);
        return g!=null && g[1]>0;
    }

    /** The join Phi for a not-placeable edge pointer: the value-Phi
     *  the pointer feeds (a Phi/Parm input at a join Region), or --
     *  when the pointer is defined by the join itself (e.g. the
     *  allocation's Proj0 controlled by a loop-head Region) -- the
     *  first value-Phi output of the pointer's def Region whose
     *  points-to contains the site. Null when no such Phi exists.
     *  Purity is PointsTo-exact: PURE only when the Phi's points-to
     *  is exactly this site with no unknown. */
    private CpaEdgeAmbiguity.PhiInfo joinPhiFor(Node ptr, PointsTo.Site site) {
        Node phi = null;
        CFGNode join = null;
        if( ptr!=null ) {
            for( Node o : new ArrayList<>(ptr._outputs) ) {
                if( o instanceof PhiNode ph && !(ph instanceof MemPhiNode)
                    && ph.in(0) instanceof RegionNode r ) { phi = ph; join = r; break; }
            }
        }
        if( phi==null ) {
            CFGNode defB = ptr==null ? null : defBlock(ptr);
            if( defB instanceof RegionNode r ) {
                for( Node o : new ArrayList<>(r._outputs) ) {
                    if( o instanceof PhiNode ph && !(ph instanceof MemPhiNode) ) {
                        PointsTo.Points p = _code._allocation._pointsTo.getPts(ph);
                        if( p!=null && p._sites.contains(site) ) { phi = ph; join = r; break; }
                    }
                }
                if( phi==null ) {
                    for( Node o : new ArrayList<>(r._outputs) ) {
                        if( o instanceof PhiNode ph && !(ph instanceof MemPhiNode) ) { phi = ph; join = r; break; }
                    }
                }
            }
        }
        if( phi==null ) return null;
        PointsTo.Points pp = _code._allocation._pointsTo.getPts(phi);
        return new CpaEdgeAmbiguity.PhiInfo(phi, join,
            CpaEdgeAmbiguity.purityOf(pp, site));
    }

    // ---- edge-CEGAR phiJoin refinement ------------------------------
    //
    // A PHI_DISAGREE arm edge (the pointer's def block is a join
    // Region that does not dominate the free block) is refined by
    // splitting the edge AT THE JOIN in the pass's own CFG view: the
    // arm edge is refined away and the JOIN PHI itself is freed at
    // the join's exit frontier edge -- the first edge out of the join
    // Region where may-use is false and the Phi dominates the free
    // block. The Phi is used directly as the free's ptr (ptrForEdge
    // is bypassed: the arm pointer is a Phi INPUT, not the joined
    // value). The totality checker works on freeBlocks, so a free in
    // the join-exit block covers paths through the join; rule (2)
    // reads guarded may-use at afterBlock, which is may-false by the
    // exit-edge choice.
    //
    // Guards (all required; a rejected plan leaves the arm edge to
    // the normal attempt, which records the usual PHI_DISAGREE note):
    //  (1) the join Phi is PURE for this site (points-to exactly
    //      {site}, no unknown) -- a multi-site Phi denotes several
    //      objects and freeing it is unsafe;
    //  (2) the join Region is NOT a LoopNode -- a free at a loop-head
    //      exit would execute per iteration (OLD-instance semantics,
    //      not MR);
    //  (3) ALL successors of the join Region are may-false for the
    //      site -- else the free at the end of the join block would
    //      execute on live paths (the checker rule (2) only reads
    //      the attempted edge's afterBlock, so this guard is the
    //      real protection);
    //  (4) the exit edge has a single covering placement: a Region
    //      successor (the free lands at the end of the join block,
    //      covering every path through the join) or a single
    //      successor overall; a multi-successor join with no Region
    //      successor cannot be covered by one exit free;
    //  (5) the exit-edge insertion itself must succeed (placeable()
    //      + a mem value at the edge), checked by inspecting the
    //      records it adds.
    // Exit edges claimed by an applied plan are skipped by the normal
    // edge loops (below): the normal attempt there would free the arm
    // pointer -- a different node denoting the same object -- which
    // is a double free of the object the join free already covers.

    private int _phiJoinApplied;
    private final Map<String,Integer> _phiJoinRejected = new TreeMap<>();

    private void phiJoinReject(String why) { _phiJoinRejected.merge(why, 1, Integer::sum); }

    /** One-line per-run phiJoin accounting; null when no phiJoin key
     *  was active and nothing was applied or rejected. */
    private String phiJoinSummary() {
        if( _refs.phiJoin.isEmpty() && _phiJoinApplied==0 && _phiJoinRejected.isEmpty() ) return null;
        return "phiJoin: keys=" + _refs.phiJoin.size() + " applied=" + _phiJoinApplied
            + " rejected=" + _phiJoinRejected;
    }

    /** Phi-predicate discovery (CEGAR phiPred; CpaPhiPred). For each
     *  site whose frontier has an edge whose live pointer flows
     *  through a join Phi, discover the use predicate for that Phi
     *  and record it, keyed by site nid. Discovery is informational
     *  for sites that need no refinement -- the predicate is printed
     *  in the run output -- and becomes a refinement candidate only
     *  when a SKIPPED frontier edge of the site classifies NOT_USE
     *  under the predicate (the predicate says no use can happen
     *  through that edge, so the free belongs at the split point;
     *  see selectPhiPred in runCegar). Runs on the pre-checkpoint
     *  state (same window as detectAmbiguity): insertAll has run, so
     *  the SKIPPED frees are visible, but checkTotality() has not
     *  yet rebuilt _all/_cfg/_byNid. The candidate set is kept in
     *  _phiPredCandidates for run() to attach to the RunResult. */
    private final Set<Integer> _phiPredCandidates = new HashSet<>();

    private Map<Integer,CpaPhiPred.PhiPredicate> discoverPhiPredicates() {
        Map<Integer,CpaPhiPred.PhiPredicate> out = new LinkedHashMap<>();
        CpaStmt st = _cpa.stmt();
        if( st==null ) return out;
        for( SiteRecord rec : _sites ) {
            PointsTo.Site site = rec.site;
            NewNode nnn = (NewNode)rec.decision.site;
            List<String> edges = rec.decision.guardedFrontier.isEmpty()
                ? rec.decision.frontier : rec.decision.guardedFrontier;
            // Every join Phi of the site, not just the first: a site
            // can flow through several joins (e.g. new#4891 on
            // TicTacToe flows through Phi#14956 and through the
            // ambiguous Phi#6381), and the ambiguous one is the one
            // the split must be judged against. The first predicate
            // is the one printed; all of them are candidate-checked.
            List<CpaPhiPred.PhiPredicate> sitePreds = new ArrayList<>();
            Set<Integer> seenPhis = new HashSet<>();
            for( String edgeText : edges ) {
                int arrow = edgeText.indexOf("->");
                if( arrow < 0 ) continue;
                Node fromN = _byNid.get(Integer.parseInt(edgeText.substring(0, arrow)));
                if( !(fromN instanceof CFGNode from) ) continue;
                String toS = edgeText.substring(arrow+2);
                CFGNode to = toS.equals("end") ? null
                    : (_byNid.get(Integer.parseInt(toS)) instanceof CFGNode t ? t : null);
                if( to==null && !toS.equals("end") ) continue;
                Node ptr = ptrForEdge(site, nnn, from, to);
                if( ptr==null ) continue;
                CpaEdgeAmbiguity.PhiInfo pi = joinPhiFor(ptr, site);
                if( pi==null || pi.phi()==null || pi.join()==null ) continue;
                if( !seenPhis.add(pi.phi()._nid) ) continue;
                CpaPhiPred.PhiPredicate pred = CpaPhiPred.discover(st, site, pi.phi(), pi.join(), _succ);
                if( pred!=null ) sitePreds.add(pred);
            }
            if( sitePreds.isEmpty() ) continue;
            out.putIfAbsent(nnn._nid, sitePreds.get(0));
            // Candidate? A SKIPPED frontier edge of this site that
            // classifies NOT_USE under ANY of the site's predicates:
            // the free belongs at the split point, and the
            // downstream-consumer mem lookup (memAtEdge case 5)
            // supplies its mem.
            for( CpaPhiPred.PhiPredicate pred : sitePreds ) {
                Map<CFGNode,Set<Set<Integer>>> pg = CpaPhiPred.pathGuards(pred.join(), _succ);
                boolean found = false;
                for( InsertedFree f : rec.frees ) {
                    if( !f.status.equals("SKIPPED") || f.edge==null ) continue;
                    int arrow = f.edge.indexOf("->");
                    if( arrow < 0 ) continue;
                    Node fromN = _byNid.get(Integer.parseInt(f.edge.substring(0, arrow)));
                    if( !(fromN instanceof CFGNode from) ) continue;
                    String toS = f.edge.substring(arrow+2);
                    CFGNode to = toS.equals("end") ? null
                        : (_byNid.get(Integer.parseInt(toS)) instanceof CFGNode t ? t : null);
                    if( to==null && !toS.equals("end") ) continue;
                    Set<Set<Integer>> eg = CpaPhiPred.edgeGuards(pg, from, to);
                    if( CpaPhiPred.classify(st, pred, eg)==CpaPhiPred.EdgeClass.NOT_USE ) {
                        _phiPredCandidates.add(nnn._nid);
                        found = true;
                        break;
                    }
                }
                if( found ) break;
            }
        }
        return out;
    }

    /** One-line per-run phiPred accounting; null when no predicate
     *  was discovered. Prints the discovered predicate(s) verbatim:
     *  Allan wants to SEE the predicate CEGAR figured out, not just
     *  its effect. Capped: at most 5 predicates, 3 disjuncts each --
     *  TicTacToe discovers dozens of long DNFs, and printing them
     *  all floods the run output (one uncapped run printed 136KB).
     *  The candidate count (sites with a SKIPPED edge classifying
     *  NOT_USE) is always printed in full. */
    private String phiPredSummary(Map<Integer,CpaPhiPred.PhiPredicate> preds) {
        if( preds==null || preds.isEmpty() ) return null;
        StringBuilder sb = new StringBuilder("phiPred: " + preds.size() + " predicate(s), "
            + _phiPredCandidates.size() + " candidate(s)");
        int shown = 0;
        for( var e : preds.entrySet() ) {
            if( shown>=5 ) break;
            shown++;
            CpaPhiPred.PhiPredicate p = e.getValue();
            sb.append(" new#").append(e.getKey()).append(" Phi#").append(p.phi()._nid)
              .append(" @Region#").append(p.join()._nid)
              .append(" [").append(p.format(_byNid, 3)).append("]");
        }
        if( preds.size() > shown ) sb.append(" ... and " + (preds.size()-shown) + " more");
        return sb.toString();
    }

    /** May-use of a site at a block, guarded where available, plain
     *  otherwise (mirrors checkTotality rule (2)); absent = false. */
    private boolean mayUseAt(PointsTo.Site site, CFGNode b) {
        Map<CFGNode,Set<PointsTo.Site>> gmay = _cpa.guardedMayUse();
        Set<PointsTo.Site> at = gmay!=null ? gmay.get(b) : null;
        if( at==null ) {
            Map<CFGNode,Set<PointsTo.Site>> may = _cpa.mayUse();
            at = may==null ? null : may.get(b);
        }
        return at!=null && at.contains(site);
    }

    /** Apply one phiJoin plan for arm edge `arm` (keyed in
     *  _refs.phiJoin). Returns true iff the join free was inserted:
     *  the arm edge is then refined away (caller removes it from
     *  the normal loop) and the exit edge is claimed. */
    private boolean applyPhiJoin(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                 CpaFree.Decision d, Edge arm, Node armPtr, Set<String> claimedExit) {
        CpaEdgeAmbiguity.PhiInfo pi = joinPhiFor(armPtr, site);
        if( pi==null || pi.phi()==null || pi.join()==null ) { phiJoinReject("no-join-phi"); return false; }
        if( pi.purity()!=CpaEdgeAmbiguity.PhiPurity.PURE ) { phiJoinReject("not-pure:"+pi.purity()); return false; }
        CFGNode join = pi.join();
        if( join instanceof LoopNode ) { phiJoinReject("loop-join"); return false; }
        List<CFGNode> succs = _succ.getOrDefault(join, List.of());
        if( succs.isEmpty() ) { phiJoinReject("no-exit-edge"); return false; }
        for( CFGNode s : succs )
            if( mayUseAt(site, s) ) { phiJoinReject("successor-live"); return false; }
        // The exit edge: a Region successor puts the free at the end
        // of the join block (covering every path through the join);
        // otherwise the join must have a single successor, whose
        // start-of-block free covers the only exit path.
        CFGNode exitTo = null;
        for( CFGNode s : succs )
            if( s instanceof RegionNode ) { exitTo = s; break; }
        if( exitTo==null ) {
            if( succs.size()==1 ) exitTo = succs.get(0);
            else { phiJoinReject("multi-successor-join"); return false; }
        }
        Edge exit = new Edge(join, exitTo, join._nid + "->" + exitTo._nid);
        int before = rec.frees.size();
        insertSharedOnEdge(rec, site, nnn, d, exit, pi.phi());
        boolean ok = rec.frees.subList(before, rec.frees.size()).stream()
            .anyMatch(f -> f.status.equals("INSERTED") && f.edge.equals(exit.text()));
        if( !ok ) { phiJoinReject("exit-unplaceable"); return false; }
        _phiJoinApplied++;
        claimedExit.add(exit.text());
        rec.frees.add(new InsertedFree(d, null, null, arm.text(), "SKIPPED",
            "phiJoin-refined: join Phi#" + pi.phi()._nid + " freed at exit edge " + exit.text(), null));
        return true;
    }

    private CpaEdgeAmbiguity.AmbiguityReport detectAmbiguity() {
        List<CpaEdgeAmbiguity.AmbiguousEdge> amb = new ArrayList<>();
        Map<CpaEdgeAmbiguity.Cause,Integer> byCause = new EnumMap<>(CpaEdgeAmbiguity.Cause.class);
        int resolved = 0, frontier = 0, guardAmb = 0, factoryEx = 0, entryArt = 0, outScope = 0;
        int loopCarriedSites = 0;
        CpaStmt st = _cpa.stmt();
        for( SiteRecord rec : _sites ) {
            if( rec.factoryReturned ) { factoryEx++; continue; }
            PointsTo.Site site = rec.site;
            if( site==null || !(rec.decision.site instanceof NewNode nnn) ) continue;
            if( rec.status.equals("SKIPPED") && isLoopCarried(rec) ) loopCarriedSites++;
            Map<String,Boolean> insertedByEdge = new HashMap<>();
            Map<String,String> noteByEdge = new HashMap<>();
            for( InsertedFree f : rec.frees ) {
                if( f.status.equals("INSERTED") ) insertedByEdge.put(f.edge, true);
                else if( f.status.equals("SKIPPED") && f.detail!=null
                    && f.detail.startsWith("phiJoin-refined:") ) insertedByEdge.put(f.edge, true);
                else if( f.status.equals("SKIPPED") && !noteByEdge.containsKey(f.edge) )
                    noteByEdge.put(f.edge, f.detail);
            }
            boolean loopCarried = isLoopCarried(rec);
            boolean anyInserted = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
            // In-scope edges for this site, mirroring insertForSite's
            // split: the allocating function plus its transitive
            // callers. Anything else is a callee edge (a use of a
            // parameter in a callee, whose free belongs in the caller)
            // or a function-entry artifact -- out of scope for the
            // pass, counted separately, never LOOP_CARRIED.
            CFGNode allocCfg = cfgOf(nnn);
            FunNode siteFun = allocCfg==null ? null : funOf(allocCfg);
            Set<FunNode> callerSet = null;
            if( siteFun!=null ) {
                callerSet = new HashSet<>(transitiveCallers(siteFun));
                callerSet.add(siteFun);
            }
            for( String fe : rec.decision.guardedFrontier ) {
                frontier++;
                if( insertedByEdge.getOrDefault(fe, false) ) { resolved++; continue; }
                int arrow = fe.indexOf("->");
                int fromNid = Integer.parseInt(fe.substring(0, arrow));
                String toS = fe.substring(arrow+2);
                Node fromN = _byNid.get(fromNid);
                CFGNode from = fromN instanceof CFGNode c ? c : null;
                CFGNode to = null;
                if( !toS.equals("end") ) {
                    Node toN = _byNid.get(Integer.parseInt(toS));
                    if( toN instanceof CFGNode c2 ) to = c2;
                }
                FunNode ff = from==null ? null : funOf(from);
                FunNode tf = to==null ? ff : funOf(to);
                boolean inScope = callerSet!=null && callerSet.contains(ff)
                    && (to==null || callerSet.contains(tf));
                String note = noteByEdge.get(fe);
                CpaEdgeAmbiguity.GuardMeasurement gm = CpaEdgeAmbiguity.measureGuard(
                    st, site, from, to,
                    ifNid -> {
                        Node n = _byNid.get(ifNid);
                        return n instanceof CFGNode cg ? headOf(cg) : null;
                    },
                    this::dominates);
                if( gm.ambiguous() ) guardAmb++;
                CpaEdgeAmbiguity.Cause cause;
                String datum;
                boolean refinable = false;
                if( note!=null && note.contains("needs field-load synthesis") ) {
                    cause = CpaEdgeAmbiguity.Cause.FIELD_LOAD;
                    datum = "cross-function Return edge; no field of the returned object holds this site";
                } else if( note!=null && note.contains("no mem value found at edge") ) {
                    if( to instanceof CProjNode p && p.in(0) instanceof IfNode iff ) {
                        cause = CpaEdgeAmbiguity.Cause.NO_MEM_IF;
                        datum = "If#" + iff._nid;
                        refinable = true; // predecessor-walk mem (memAtEndOfBlock)
                    } else {
                        cause = CpaEdgeAmbiguity.Cause.OTHER;
                        datum = "no mem at edge " + fe + " (successor is not an If arm)";
                    }
                } else if( note!=null && note.contains("not placeable here") ) {
                    Node ptr = ptrForEdge(site, nnn, from, to);
                    CFGNode defB = ptr==null ? null : defBlock(ptr);
                    // A FunNode IS a RegionNode (function entry), but a
                    // value defined there is not a join-Phi disagreement
                    // -- it is a cross-function scope failure, so it
                    // stays OTHER. Only a genuine join / loop-head
                    // Region is PHI_DISAGREE.
                    if( defB instanceof RegionNode && !(defB instanceof FunNode) ) {
                        CpaEdgeAmbiguity.PhiInfo pi = joinPhiFor(ptr, site);
                        String phiDatum = pi==null ? "no value-Phi at join"
                            : "phi#" + pi.phi()._nid + " " + pi.purity();
                        datum = "ptr#" + (ptr==null ? -1 : ptr._nid)
                            + " defBlock Region#" + defB._nid + " " + phiDatum;
                        cause = CpaEdgeAmbiguity.Cause.PHI_DISAGREE;
                        refinable = pi!=null && pi.purity()==CpaEdgeAmbiguity.PhiPurity.PURE;
                    } else {
                        cause = CpaEdgeAmbiguity.Cause.OTHER;
                        datum = "ptr#" + (ptr==null ? -1 : ptr._nid)
                            + " defBlock#" + (defB==null ? -1 : defB._nid)
                            + (defB instanceof FunNode ? " (function-entry Region, not a join)" : " (not a Region)");
                    }
                } else if( note!=null && note.contains("successor ctrl input is not the edge source") ) {
                    cause = CpaEdgeAmbiguity.Cause.CTRL_SHAPE;
                    datum = note;
                } else if( gm.ambiguous() ) {
                    cause = CpaEdgeAmbiguity.Cause.GUARD;
                    datum = "If#" + gm.ifNid() + " arm " + gm.arm()
                        + (gm.ifDominatesEdge() ? " dominates edge" : " does NOT dominate edge");
                    refinable = gm.ifDominatesEdge();
                } else if( fromNid==2 ) {
                    cause = CpaEdgeAmbiguity.Cause.OTHER;
                    datum = "entry edge (flat-CFG artifact: no pointer in scope at program entry)";
                    entryArt++;
                } else if( !inScope ) {
                    cause = CpaEdgeAmbiguity.Cause.OTHER;
                    datum = "callee / out-of-scope edge (free belongs in the caller, not here)";
                    outScope++;
                } else if( loopCarried ) {
                    cause = CpaEdgeAmbiguity.Cause.LOOP_CARRIED;
                    datum = "statement fallback gate-blocked on all " + _stmtGate.get(nnn._nid)[0] + " use block(s)";
                } else if( note==null ) {
                    cause = CpaEdgeAmbiguity.Cause.OTHER;
                    datum = anyInserted
                        ? "caller edge not tried (an in-function free already exists)"
                        : "edge never attempted (in-scope)";
                } else {
                    cause = CpaEdgeAmbiguity.Cause.OTHER;
                    datum = note;
                }
                amb.add(new CpaEdgeAmbiguity.AmbiguousEdge(nnn._nid, fe, cause, datum, refinable));
                byCause.merge(cause, 1, Integer::sum);
            }
        }
        return new CpaEdgeAmbiguity.AmbiguityReport(amb, byCause, resolved, frontier,
            guardAmb, factoryEx, entryArt, outScope, loopCarriedSites);
    }

    private void insertForSite(SiteRecord rec, PointsTo.Site site, NewNode nnn, CpaFree.Decision d) {
        CFGNode allocCfg = cfgOf(nnn);
        FunNode siteFun = allocCfg==null ? null : funOf(allocCfg);

        // Frontier edges, split by construction into in-function edges
        // and cross-function (caller) edges. The analysis's frontier is
        // whole-program: a site whose object escapes via Return (directly,
        // or stored into a field of a returned object, e.g. _grow's
        // buffer) has its death in its CALLERS, not in its own function.
        // The old code only ever tried in-function edges, and the CEGAR
        // loop recovered caller edges as a *refinement* after a failed
        // run. That is backwards: the frontier itself says where the
        // object dies, so caller edges are tried by construction --
        // first the in-function edges, then (only if none of them
        // placed a free) the caller edges. Edges in a callee are still
        // never insertion points: a frontier edge in a callee is a use
        // of a parameter, and the free belongs in the caller after the
        // call returns. Edges out of Start (2->X, function entries)
        // are dropped as before: no pointer is in scope there.
        // (CEGAR's crossFun knob is subsumed by this for site edges;
        // it is retained for the factory-value path, which still gates
        // on valueCrossFun.)
        Set<FunNode> callerSet = null;
        if( siteFun!=null ) {
            callerSet = new HashSet<>(transitiveCallers(siteFun));
            callerSet.add(siteFun);
        }
        List<Edge> inFunEdges = new ArrayList<>();
        List<Edge> crossEdges = new ArrayList<>();
        for( String fe : d.guardedFrontier ) {
            int arrow = fe.indexOf("->");
            int fromNid = Integer.parseInt(fe.substring(0, arrow));
            String toS = fe.substring(arrow+2);
            Node fromN = _byNid.get(fromNid);
            if( !(fromN instanceof CFGNode from) ) continue;
            FunNode ff = funOf(from);
            if( toS.equals("end") ) {
                if( ff==siteFun ) inFunEdges.add(new Edge(from, null, fe));
                else if( callerSet!=null && callerSet.contains(ff) ) crossEdges.add(new Edge(from, null, fe));
                continue;
            }
            Node toN = _byNid.get(Integer.parseInt(toS));
            if( !(toN instanceof CFGNode to) ) continue;
            FunNode tf = funOf(to);
            if( ff==siteFun && tf==siteFun ) inFunEdges.add(new Edge(from, to, fe));
            else if( callerSet!=null && callerSet.contains(ff) && callerSet.contains(tf) )
                crossEdges.add(new Edge(from, to, fe));
        }
        List<Edge> edges = inFunEdges;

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
        case "RETAINED" -> {
            // Retained-no-free: the honest exit for a retention
            // boundary.  Inserting the frontier free would speculate
            // that the retaining side is done with the object, which
            // is the unsoundness Cliff's RETAINED verdict names;
            // totality reports this as a named RETAINED failure.
            rec.status = "RETAINED";
            rec.reclamationNote = "retained-no-free: " + d.reason;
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

        // CEGAR recency refinement: if the loop refined this site to
        // OLD-instance frees, insert the per-iteration free of the
        // previous instance now; the normal edge insertion below still
        // places the most-recent instance's free.
        if( _refs.oldFree.contains(nnn._nid) ) insertOldFree(rec, site, nnn, d);

        if( edges.isEmpty() && !usesInFun ) {
            // Never used in its own function: free right after the allocation.
            CFGNode B = cfgOf(nnn);
            Node M = memProjOf(nnn);
            insertSharedAtBlockEnd(rec, site, nnn, d, B, M, ptrFor(nnn), "fallback");
            rec.status = "INSERTED";
            return;
        }
        // Edge-CEGAR phiJoin plans (see applyPhiJoin): for each arm
        // edge keyed in _refs.phiJoin, replace the arm-edge placement
        // with a free of the join Phi at the join's exit edge. The
        // pre-process runs over in-function and caller edges alike; a
        // refined-away arm edge is removed from its list, and an exit
        // edge claimed by an applied plan is skipped by the normal
        // loops below (its free already exists -- the normal attempt
        // there would free the arm pointer, a different node denoting
        // the same object, i.e. a double free).
        Set<String> claimedExit = new HashSet<>();
        if( !_refs.phiJoin.isEmpty() ) {
            for( List<Edge> list : List.of(edges, crossEdges) ) {
                for( Edge e : new ArrayList<>(list) ) {
                    if( !_refs.phiJoin.contains(nnn._nid + ":" + e.text()) ) continue;
                    if( applyPhiJoin(rec, site, nnn, d, e,
                            ptrForEdge(site, nnn, e.from(), e.to()), claimedExit) )
                        list.remove(e);
                }
            }
        }
        for( Edge e : edges ) {
            if( claimedExit.contains(e.text()) ) {
                rec.frees.add(new InsertedFree(d, null, null, e.text(), "SKIPPED",
                    "phiJoin-claimed: exit edge already freed by the join-Phi free", null));
                continue;
            }
            insertSharedOnEdge(rec, site, nnn, d, e, ptrForEdge(site, nnn, e.from(), e.to()));
        }
        boolean anyInserted = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
        if( !anyInserted && !crossEdges.isEmpty() ) {
            // By construction, not by counterexample: no in-function
            // edge placed a free, so the object outlives this function
            // and its death is in a caller. Try the caller frontier
            // edges (the CEGAR loop used to be the only route here).
            for( Edge e : crossEdges ) {
                if( claimedExit.contains(e.text()) ) {
                    rec.frees.add(new InsertedFree(d, null, null, e.text(), "SKIPPED",
                        "phiJoin-claimed: exit edge already freed by the join-Phi free", null));
                    continue;
                }
                insertSharedOnEdge(rec, site, nnn, d, e, ptrForEdge(site, nnn, e.from(), e.to()));
            }
            anyInserted = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
        }
        if( !anyInserted ) {
            // Statement-level fallback: no edge (in-function or
            // caller) placed a free. Free after the last use statement
            // in the site's function, where the pointer operand and
            // the mem value are available by construction.
            insertAfterLastUse(rec, site, nnn, d, siteFun);
            anyInserted = rec.frees.stream().anyMatch(f -> f.status.equals("INSERTED"));
        }
        rec.status = anyInserted ? "INSERTED" : "SKIPPED";
        if( rec.status.equals("SKIPPED") && rec.reclamationNote==null )
            rec.reclamationNote = "in-function and caller frontier edges all skipped (see per-edge notes)";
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
                // CEGAR guard (only once this value was refined): the
                // blind "free right after the call" fallback is sound
                // only when the value is never used anywhere. If it is
                // used (in a caller, or anywhere the in-function
                // frontier cannot see), freeing here is a
                // free-before-use; leave it SKIPPED for the caller's
                // own value to cover.
                if( _refs.valueCrossFun.contains(v._nid)
                    && mayUseForValue(v, null).values().stream().anyMatch(b -> b) ) {
                    rec.frees.add(new InsertedFree(d, null, null, "value#"+v._nid, "SKIPPED",
                        "value is used somewhere but has no frontier edge in this function; not freed here (cross-function placement needed)", null));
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

    /** CEGAR recency refinement: the OLD-instance free for an
     *  accumulating loop site. The site's abstract object stands for
     *  many concrete objects (one per iteration); the normal edge
     *  insertion frees only the most-recent one after the loop. This
     *  frees the PREVIOUS instance once per iteration, at the end of
     *  the loop body, freeing the loop-carried Phi value (which in
     *  iteration i+1 IS instance i). Iteration 0 frees the initial
     *  value (null) -- a no-op.
     *
     *  Soundness guard: the OLD instance must be unobservable after
     *  it is superseded. The only way to observe it is to load a
     *  reference field of the site (the retaining field, e.g. `next`)
     *  from a value whose points-to contains the site; if any such
     *  load exists anywhere, the refinement does not apply and the
     *  site is left exactly as the baseline left it. (Reading a
     *  scalar field, e.g. `x`, cannot observe an old instance: the
     *  load's base is the live head, and the value read is a scalar.)
     *  The per-instance argument -- OLD frees cell_{i-1} in iteration
     *  i, the MR free frees cell_{n-1}, different objects -- is
     *  recorded in the note and in the code comments, not in the
     *  checker: the checker's coverage rule sees the OLD free in the
     *  allocation's own block and passes trivially. That is honest
     *  only together with this guard, so the guard is the load-bearing
     *  part. What this does NOT generalize to: loops where the
     *  retaining field is read after supersession (guard refuses),
     *  loops with more than one live instance per iteration, or
     *  sites whose loop Phi cannot be found. */
    private void insertOldFree(SiteRecord rec, PointsTo.Site site, NewNode nnn, CpaFree.Decision d) {
        CFGNode allocB = cfgOf(nnn);
        if( allocB==null || !inLoop(allocB) ) {
            rec.frees.add(new InsertedFree(d, null, null, "old-instance", "SKIPPED",
                "OLD-instance refinement does not apply: allocation is not in a loop", null));
            return;
        }
        // The loop-carried Phi for the site: a value Phi at a LoopNode
        // in the allocation's loop, whose points-to contains the site
        // and whose backedge input flows from this NewNode.
        Node phi = null;
        for( CFGNode l : _cfg ) {
            if( !(l instanceof LoopNode ln) || l instanceof StartNode ) continue;
            if( !dominates(ln, allocB) || !reaches(allocB, ln) ) continue;
            for( Node o : new ArrayList<>(ln._outputs) ) {
                if( !(o instanceof PhiNode p) || o instanceof MemPhiNode ) continue;
                PointsTo.Points pts = _code._allocation._pointsTo.getPts(p);
                if( pts==null || !pts._sites.contains(site) ) continue;
                for( int i=1; i<p.nIns(); i++ ) {
                    Node in = p.in(i);
                    if( in!=null && flowsFromNew(in, nnn) ) { phi = p; break; }
                }
                if( phi!=null ) break;
            }
            if( phi!=null ) break;
        }
        if( phi==null ) {
            rec.frees.add(new InsertedFree(d, null, null, "old-instance", "SKIPPED",
                "OLD-instance refinement does not apply: no loop-carried Phi found for the site", null));
            return;
        }
        // Guard: no load of a reference field of the site's type from a
        // base whose points-to contains the site, anywhere in the program.
        for( Node n : _all ) {
            if( !(n instanceof LoadNode ld) ) continue;
            if( !(ld._type instanceof TypeMemPtr) ) continue; // scalar field: cannot observe an old instance
            Node base = ld.ptr();
            if( base==null ) continue;
            PointsTo.Points p = _code._allocation._pointsTo.getPts(base);
            if( p!=null && p._sites.contains(site) ) {
                rec.frees.add(new InsertedFree(d, null, null, "old-instance", "SKIPPED",
                    "OLD-instance refinement does not apply: reference field `"+ld._name
                    +"` is loaded from the site (Load#"+ld._nid+"); old instances are observable", null));
                return;
            }
        }
        // Place at the end of the loop body block (the allocation's
        // block), with the mem live at the end of that block: the free
        // must be ordered after the body stores (in particular the
        // store of the new head), so it takes the block's end mem.
        Node M = memAtEndOfBlock(allocB);
        if( M==null ) {
            rec.frees.add(new InsertedFree(d, null, null, "old-instance", "SKIPPED",
                "OLD-instance refinement does not apply: no mem value at end of loop body block", null));
            return;
        }
        int before = rec.frees.size();
        insertAtBlockEnd(rec, site, nnn, d, allocB, M, phi, "old-instance");
        for( int i=before; i<rec.frees.size(); i++ ) {
            InsertedFree f = rec.frees.get(i);
            if( f.status.equals("INSERTED") ) {
                f.oldInstance = true;
                f.detail += " (OLD instance: frees loop-carried Phi#"+phi._nid
                    + ", the previous iteration's object; MR free covers the last instance)";
            }
        }
    }

    /** Does value v flow from NewNode nnn? v==Proj0(nnn), or v is a
     *  ReadOnly/Phi wrapper around a value that does. (Simple wraps
     *  loop-carried values in ReadOnlyNode on the backedge.) */
    private boolean flowsFromNew(Node v, NewNode nnn) {
        Set<Node> seen = new HashSet<>();
        Deque<Node> work = new ArrayDeque<>(List.of(v));
        while( !work.isEmpty() ) {
            Node x = work.pop();
            if( x==nnn ) return true;
            if( !seen.add(x) ) continue;
            if( x instanceof ProjNode p && p.in(0)==nnn && p._idx==0 ) return true;
            if( x instanceof ReadOnlyNode || x instanceof PhiNode )
                for( int i=0; i<x.nIns(); i++ )
                    if( x.in(i)!=null ) work.add(x.in(i));
        }
        return false;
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
        // Edge-CEGAR: GCM-consistent definition block for a floating
        // value. GlobalCodeMotion._schedEarly schedules a node with no
        // ctrl, or any MemOp, at the deepest of its inputs' blocks
        // (its ctrl, if any, is only a floor) -- NOT where cfgOf's
        // input walk lands. That walk can reach Start through a
        // constant input, so a floating field load (e.g. Load#31469,
        // the aryu8 buffer load, in(0)==null) looks like it dominates
        // everywhere while GCM schedules it at its deepest input's
        // block (CallEnd#373, idepth 50) and refuses a free on an arm
        // that block does not dominate: _doSchedLate's
        // early.dominates(lca) assert fails, and with asserts off the
        // idom walk in find_anti_dep runs past the top (NPE). The
        // free at 199->200 / 265->266 using that load as ptr is the
        // case: domLCA(#200,#266) is If#199, which #373 does not
        // dominate, while #407 (dominated by #373) schedules fine.
        // So for such values the def block is the deepest-input
        // block; placeable() then correctly reports the arm edges
        // unplaceable (advance may still find a downstream edge).
        if( v instanceof MemOpNode || (v.nIns()==0 || v.in(0)==null) ) {
            CFGNode early = gcmEarly(v, new HashSet<>());
            if( early!=null ) return early;
        }
        return cfgOf(v);
    }

    /** Deepest-input block of v, mirroring GlobalCodeMotion._schedEarly:
     *  the block of v's ctrl if any, else the deepest block among v's
     *  inputs (recursing into floating inputs, whose own block is
     *  likewise their deepest input). Null when no input resolves to
     *  a block. */
    private CFGNode gcmEarly(Node v, Set<Node> seen) {
        if( v==null || !seen.add(v) ) return null;
        if( v instanceof CFGNode c ) return headOf(c);
        CFGNode early = null;
        if( v.nIns()>0 && v.in(0) instanceof CFGNode c ) early = headOf(c);
        for( int i=1; i<v.nIns(); i++ ) {
            Node in = v.in(i);
            if( in==null ) continue;
            CFGNode c = null;
            if( in instanceof CFGNode ic ) c = headOf(ic);
            else if( in.nIns()>0 && in.in(0) instanceof CFGNode ic ) c = headOf(ic);
            else c = gcmEarly(in, seen);
            if( c!=null && (early==null || c.idepth() > early.idepth()) ) early = c;
        }
        return early;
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
                            if( p!=null && p._sites.contains(site) ) return phi.in(i);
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
        // CEGAR cross-function edge: the free lives in the SUCCESSOR's
        // function (a caller), so the pointer is looked up there --
        // the caller's value for the site (e.g. the field load of a
        // buffer stored into a returned object), not the callee's
        // Proj0, which is out of scope in the caller.
        FunNode fun = funOf(c);
        CFGNode start = c;
        if( s!=null && funOf(s)!=null && funOf(s)!=fun ) { fun = funOf(s); start = s; }
        Set<CFGNode> seen = new HashSet<>();
        Deque<CFGNode> work = new ArrayDeque<>(List.of(start));
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            if( !seen.add(b) ) continue;
            Node op = useOperandInBlock(b, site);
            if( op!=null ) return op;
            for( CFGNode p : _pred.getOrDefault(b, List.of()) )
                if( fun==null || funOf(p)==fun ) work.add(p);
        }
        return ptrFor(nnn);
    }

    /** May-use of one VALUE (not one site): CFG nodes from which a use
     *  of value v is reachable. UNION semantics: a use counts if ANY
     *  pointer input of the use node has v flowing into it, regardless
     *  of which site the use is attributed to. A call-result value's
     *  points-to set can contain many sites; the value denotes ONE
     *  of those objects at runtime, so its lifetime ends at its last
     *  use over all of them -- union semantics is the right frontier
     *  for the value. It does NOT follow that one free of the value
     *  covers every sharing site: co-existing sites are distinct
     *  objects and only the denoted one is reclaimed (the shared-
     *  free accounting at _sharedFrees / auditSharedFrees).
     *  A FreeNode is a kill, not a read: it is not counted as a use,
     *  or a second free downstream would look like a use-after-free
     *  and the frontier would be pushed past an earlier free. A Call
     *  use also counts at its CallEnd (the callee reads the argument
     *  during the call). */
    private Map<CFGNode,Boolean> mayUseForValue(Node v, FunNode memFun) {
        Stats.mayUseForValueCalls++;
        Set<CFGNode> useLocs = new HashSet<>();
        // Memory-mediated uses (frontier computation only, when
        // memFun is the value's function): the value can be stored
        // into a field/static and loaded back as a DIFFERENT SSA
        // value denoting the same object (factory: first=make();
        // ... read(first) loads Test.first into a fresh value).
        // Pure value-flow (flowsInto) misses those, so the
        // frontier landed right after the store -- a free before
        // the read call, caught by CpaSchedCheck. The site's
        // recorded use nodes cover them: every use attributed to
        // any site in v's points-to, in v's own function, is a use
        // of the object v denotes. This can only push the frontier
        // later (both factory values free after the second read),
        // never earlier. The totality checker and the CEGAR guard
        // pass memFun=null and keep the pure value-flow semantics
        // their verdicts were calibrated against.
        PointsTo.Points vp = memFun==null ? null
            : _code._allocation._pointsTo.getPts(v);
        if( vp!=null )
            for( PointsTo.Site s : vp._sites )
                for( Node u : _cpa.useNodes().getOrDefault(s, Set.of()) ) {
                    if( u instanceof FreeNode ) continue;
                    CFGNode at = cfgOf(u);
                    if( at!=null && funOf(at)==memFun ) useLocs.add(at);
                    if( u instanceof CallNode call && call.cend()!=null
                            && funOf(call.cend())==memFun )
                        useLocs.add(call.cend());
                }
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
        // Memory-mediated extension guards (see mayUseForValue):
        // only when the object cannot outlive vfun -- v does not
        // flow into a Return of vfun, and no recorded use of its
        // sites sits in a transitive caller of vfun (such a use
        // runs after vfun returns; freeing at an in-function
        // frontier would hand the caller a freed object, which is
        // how the unguarded extension broke TicTacToe totality:
        // 41 -> 117 counterexamples). Factory's clinit has no
        // callers and returns no value, so it extends; TicTacToe
        // buffer values keep the pure frontier.
        boolean extend = vfun!=null && transitiveCallers(vfun).isEmpty()
            && !valueEscapesViaReturn(v, vfun)
            && !siteUsedInCallers(v, vfun);
        List<Edge> pure = frontierEdges(v, vfun, mayUseForValue(v, null));
        if( !extend ) return pure;
        List<Edge> ext = frontierEdges(v, vfun, mayUseForValue(v, vfun));
        return ext.isEmpty() ? pure : ext;
    }

    private boolean valueEscapesViaReturn(Node v, FunNode vfun) {
        for( CFGNode c : _cfg )
            if( c instanceof ReturnNode ret && funOf(c)==vfun
                    && ret.in(2)!=null && flowsInto(v, ret.in(2)) )
                return true;
        return false;
    }

    private boolean siteUsedInCallers(Node v, FunNode vfun) {
        Set<FunNode> callers = transitiveCallers(vfun);
        if( callers.isEmpty() ) return false;
        PointsTo.Points vp = _code._allocation._pointsTo.getPts(v);
        if( vp==null ) return false;
        for( PointsTo.Site s : vp._sites )
            for( Node u : _cpa.useNodes().getOrDefault(s, Set.of()) ) {
                CFGNode at = cfgOf(u);
                if( at!=null && callers.contains(funOf(at)) ) return true;
            }
        return false;
    }

    private List<Edge> frontierEdges(Node v, FunNode vfun,
                                     Map<CFGNode,Boolean> may) {
        // CEGAR: when this value was refined to cross-function
        // placement, its frontier may lie in its function's transitive
        // callers (the value escapes there via Return); otherwise the
        // frontier is in-function only, as before.
        Set<FunNode> allowed = null;
        if( _refs.valueCrossFun.contains(v._nid) && vfun!=null ) {
            allowed = new HashSet<>(transitiveCallers(vfun));
            allowed.add(vfun);
        }
        List<Edge> out = new ArrayList<>();
        for( CFGNode c : _cfg ) {
            if( !may.get(c) ) continue;
            if( allowed==null ) {
                if( funOf(c)!=vfun ) continue;
            } else if( !allowed.contains(funOf(c)) ) continue;
            // Every may-false successor is a frontier edge (same
            // completeness fix as CpaFree.decide(): the old form broke
            // at the first live successor and dropped genuine edges
            // that followed it in _succ order).
            for( CFGNode s : _succ.getOrDefault(c, List.of()) ) {
                if( may.get(s) ) continue;
                if( s instanceof ReturnNode ret && ret.in(2)!=null && flowsInto(v, ret.in(2)) ) continue;
                if( allowed==null ) {
                    if( funOf(s)==vfun ) out.add(new Edge(c, s, c._nid+"->"+s._nid));
                } else if( allowed.contains(funOf(s)) ) out.add(new Edge(c, s, c._nid+"->"+s._nid));
            }
            if( _succ.getOrDefault(c, List.of()).isEmpty() )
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

    /** The mem value live at the END of block b: the sink of the
     *  block's mem chain. Mem producers in a block are StoreNodes,
     *  CallEnd/ NewNode mem Projs (idx1), and MemPhi outputs of a
     *  Region head; the chain is linear (one mem version at a time),
     *  so the sink is the producer no other producer in the block
     *  takes as its mem input. With no producer in the block, the
     *  block's incoming mem: the MemPhi output if b is a Region, else
     *  the mem input of a mem-using node in b. Returns null when the
     *  chain is ambiguous (more than one sink) or empty. Used by the
     *  CEGAR mem-edge refinement and by the OLD-instance free. */
    private Node memAtEndOfBlock(CFGNode b) {
        return memAtEndOfBlock(b, null);
    }

    /** Edge-CEGAR If-mem counter: case-4 mem lookups whose value
     *  came from the predecessor walk below (per run). */
    private int _memWalkReturns;
    private int _memWalkUnblocked;
    /** Case-4 mem via the predecessor walk (counted per outermost
     *  lookup from memAtEdge). */
    private Node memAtEndOfBlockCounted(CFGNode b, CFGNode forSucc) {
        int before = _memWalkReturns;
        Node m = memAtEndOfBlock(b, forSucc);
        if( m!=null && _memWalkReturns>before ) _memWalkUnblocked++;
        return m;
    }

    /** The mem value live at the END of block b, on the edge to
     *  `forSucc` (null = any successor, the old behavior). The
     *  successor-Region MemPhi shortcut below is the subtle part: the
     *  mem that flows out of b into a successor Region is that
     *  Region's MemPhi input for b -- but ONLY for that Region. The
     *  old code took the FIRST successor Region's MemPhi input
     *  regardless of which edge the free sits on, and for a loop head
     *  that can be the loop-EXIT Region's input: post-loop mem, whose
     *  definition does not dominate a block inside the loop. A free
     *  threaded through post-loop mem crashes GCM (find_anti_dep walks
     *  an idom chain past the def block to null -- edge 7480->7482,
     *  mem MemJoin#7567). So: when the edge's successor IS a Region,
     *  only that Region's MemPhi input is used; when it is NOT a
     *  Region (e.g. an If -&gt; CProj edge), the shortcut is skipped
     *  entirely and only the block's own producers / incoming mem are
     *  used. A loop head can carry SEVERAL MemPhis (parallel mem
     *  partitions, e.g. loopcell's head has four, whose backedge inputs
     *  are MemJoin#273, Constant#271, MemJoin#277 and Store#196);
     *  they disagree, so there is no single "the" end mem. Follow
     *  memAtEdge case 2's convention and take the FIRST MemPhi's
     *  input -- the same approximation the rest of the pass already
     *  uses for Region successors. It is an approximation: the free
     *  is ordered after the stores feeding that partition, not after
     *  every store in the block. The totality checker is the backstop. */
    private Node memAtEndOfBlock(CFGNode b, CFGNode forSucc) {
        return memAtEndOfBlock(b, forSucc,
            Collections.newSetFromMap(new IdentityHashMap<>()), 0);
    }

    /** Worker with a visited set + depth cap for the predecessor
     *  walk (see the empty-producers branch). */
    private Node memAtEndOfBlock(CFGNode b, CFGNode forSucc, Set<CFGNode> seen, int depth) {
        if( b==null ) return null;
        CFGNode head = headOf(b);
        if( forSucc==null || forSucc instanceof RegionNode ) {
            List<CFGNode> succs = forSucc instanceof RegionNode
                ? List.of(forSucc) : _succ.getOrDefault(head, List.of());
            for( CFGNode s : succs ) {
                if( !(s instanceof RegionNode r) ) continue;
                for( Node o : new ArrayList<>(r._outputs) ) {
                    if( o instanceof MemPhiNode phi ) {
                        for( int i=1; i<phi.nIns(); i++ ) {
                            if( r.in(i)==head && phi.in(i)!=null ) return phi.in(i);
                        }
                    }
                }
            }
        }
        List<Node> producers = new ArrayList<>();
        for( Node n : _all ) {
            if( n instanceof StoreNode ) {
                if( cfgOf(n)==head ) producers.add(n);
            } else if( n instanceof ProjNode p && p._idx==1
                    && (p.in(0) instanceof CallEndNode || p.in(0) instanceof NewNode) ) {
                if( cfgOf(n)==head ) producers.add(n);
            } else if( n instanceof MemPhiNode phi && phi.region()==head ) {
                producers.add(n);
            } else if( n instanceof MemJoinNode ) {
                // A MemJoin joins the mem versions of parallel stores
                // in the block (e.g. the inlined constructor's field
                // stores, which all branch from the NewNode's mem
                // output). Without it, a block with two stores from
                // one mem version looks like it has two sinks and the
                // end mem is ambiguous; the join IS the end mem.
                if( cfgOf(n)==head ) producers.add(n);
            }
        }
        if( producers.isEmpty() ) {
            // Incoming mem: a MemPhi output of the Region head, else
            // the mem input of any mem-using node in the block.
            for( Node o : new ArrayList<>(head._outputs) )
                if( o instanceof MemPhiNode ) return o;
            for( Node n : _all ) {
                if( cfgOf(n)!=head ) continue;
                if( n instanceof LoadNode || n instanceof StoreNode || n instanceof CallNode
                    || n instanceof ReturnNode || n instanceof NewNode ) {
                    if( n.nIns()>1 && n.in(1)!=null ) return n.in(1);
                }
            }
            // Edge-CEGAR If-mem (corrected (B)): the block has no mem
            // producer and no mem-using node, so the mem live at its
            // end is the mem flowing INTO it -- the end mem of its
            // (unique) predecessor block. This is what unblocks
            // If->CProj edges like 199->200 in main: the If's block
            // has no mem node of its own, but its predecessor (the
            // CallEnd whose mem Proj #192 feeds the block) does.
            // The task's first form of (B) -- "the If's mem input" --
            // is wrong and was NOT implemented: IfNode.in(1) is the
            // boolean predicate (verified by probe: pred #198 is an
            // LT of type bool), not a mem input; If has no mem input
            // at all. The walk is the correction, and it is a sound
            // lookup of a value the predecessor defines, so it is
            // always-on like case 4, not a knob -- placeable() stays
            // the guard that the mem actually dominates the free's
            // block. Only a UNIQUE same-function predecessor
            // qualifies: a join's incoming mem is its MemPhi
            // (handled above), and a cross-function predecessor's mem
            // is out of scope here. Bounded by depth + visited set.
            if( depth < 64 && seen.add(head) ) {
                List<CFGNode> ps = _pred.getOrDefault(head, List.of());
                FunNode fun = funOf(head);
                CFGNode unique = null;
                for( CFGNode p : ps ) {
                    if( fun!=null && funOf(p)!=fun ) continue;
                    if( p==head ) continue;
                    if( unique!=null ) { unique = null; break; }
                    unique = p;
                }
                if( unique!=null ) {
                    Node pm = memAtEndOfBlock(unique, null, seen, depth+1);
                    if( pm!=null ) { _memWalkReturns++; return pm; }
                }
            }
            return null;
        }
        // The sink: the producer no other producer takes as mem input.
        Node sink = null;
        for( Node p : producers ) {
            boolean isInput = false;
            for( Node q : producers ) {
                if( q==p ) continue;
                for( int i=0; i<q.nIns(); i++ )
                    if( q.in(i)==p ) { isInput = true; break; }
                if( isInput ) break;
            }
            if( !isInput ) {
                if( sink!=null ) return null; // ambiguous: two sinks
                sink = p;
            }
        }
        return sink;
    }

    /** The mem value live at edge (c,s): the mem the free must thread
     *  through. Prefers values defined at or before the edge, so the free
     *  is never ordered after a mem value defined in the successor block.
     *  Returns null if no such mem can be found (edge skipped). */
    private Node memAtEdge(CFGNode c, CFGNode s) {
        return memAtEdge(c, s, null);
    }

    /** Same, with the end-of-predecessor-block mem as a 4th case (see
     *  below): promoted from a CEGAR-gated refinement to an always-on
     *  lookup -- `edgeKey` is retained for call-site compatibility and
     *  no longer gates anything. */
    private Node memAtEdge(CFGNode c, CFGNode s, String edgeKey) {
        // 0. CallEnd successor: the mem produced by the call (its mem
        // Proj, idx1). This is the mem version a free placed just after
        // the call must thread through -- previously such edges found
        // no mem at all, because a CallEnd's outputs are Projs, not
        // mem-using data nodes, so case 3 below never matched.
        if( s instanceof CallEndNode ce ) {
            for( Node o : ce._outputs )
                if( o instanceof ProjNode p && p._idx==1 ) return p;
            return new ProjNode(ce, 1, ScopeNode.MEM0).init();
        }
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
        // 4. The mem at the end of the predecessor block. The first
        // three cases look at the successor; when the successor carries
        // no mem input of its own, the edge's mem version is the last
        // mem produced in the predecessor block. This used to be a
        // CEGAR-gated refinement (memEdges); it is a sound lookup of a
        // value the predecessor defines, so it is on by construction
        // now -- placeable() below stays the guard that the mem (and
        // the pointer) actually dominate the free's block. The CEGAR
        // memEdges knob is retained but no longer gates anything.
        // The lookup is successor-aware (see memAtEndOfBlock): the
        // mem must be the version live on THIS edge, not the first
        // successor Region's MemPhi input.
        // GCM-safety guard: never return a MemJoin of loop-head mem
        // partitions as an edge mem. Such a join (e.g. MemJoin#7567
        // at 7480->7482, joining the loop head's MemPhis) has no
        // single defining block inside the loop body: its value is
        // per-iteration, and a free in the body threaded through it
        // crashes GCM's find_anti_dep (its anti-dep walk runs off the
        // idom chain to null -- the same failure class as the Dec 10
        // undominated-placement crash). The edge stays SKIPPED instead.
        // A MemJoin of single-block producers (e.g. #29848: a Proj
        // plus Stores in one block) is fine and still returned.
        // (Counted: the predecessor walk inside memAtEndOfBlock is
        // what unblocks the If->CProj no-mem edges; _memWalkUnblocked
        // reports how many edge mems it supplied this run.)
        Node m = memAtEndOfBlockCounted(c, s);
        if( m instanceof MemJoinNode mj ) {
            for( int i=0; i<mj.nIns(); i++ ) {
                Node in = mj.in(i);
                if( in instanceof MemPhiNode phi && phi.region() instanceof LoopNode )
                    return null;
            }
        }
        if( m!=null ) return m;
        // 5. Phi-predicate (CEGAR phiPred): the mem flowing on this
        //    path -- the first mem value consumed downstream of the
        //    edge. Case 4 fails when the predecessor block has two mem
        //    sinks that do not consume each other (the Phi case: a
        //    Store on the $mem partition and a MemPhi merging the
        //    b-stores in the join block), so "the" end mem is
        //    ambiguous between partitions. The downstream lookup
        //    resolves it per edge: the mem the successor chain
        //    actually consumes on this path. Gated on the phiPred
        //    refinement key for this site (see CpaPhiPred): the
        //    predicate must say no use can happen through this edge
        //    (NOT_USE) for the free to belong here at all.
        //    placeable() stays the guard that the value dominates
        //    the free's block.
        if( edgeKey!=null && _refs.phiPred.contains(siteNidOf(edgeKey)) )
            return memDownstream(s, c);
        return null;
    }

    /** Site nid from an edge key "siteNid:edgeText", or -1. */
    private static int siteNidOf(String edgeKey) {
        int colon = edgeKey.indexOf(':');
        if( colon < 0 ) return -1;
        try { return Integer.parseInt(edgeKey.substring(0, colon)); }
        catch( NumberFormatException e ) { return -1; }
    }

    /** The first mem value consumed downstream of edge (c,s): walk
     *  forward from s through CProj nodes to a Region; at a Region
     *  take the MemPhi input carried on the edge that brought us
     *  there, else the mem input of the first mem-using node in the
     *  Region's block; at any other block head take the first
     *  mem-using node's mem input. Bounded (depth 8); null when the
     *  walk finds no mem consumer. This is the per-edge answer to
     *  the two-partition ambiguity of case 4: the mem the successor
     *  chain actually consumes on THIS path, not "the" end mem of
     *  the predecessor block. */
    private Node memDownstream(CFGNode s, CFGNode c) {
        Set<CFGNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        CFGNode cur = s, prev = c;
        for( int depth=0; depth<8 && cur!=null && seen.add(cur); depth++ ) {
            if( cur instanceof RegionNode r ) {
                for( Node o : new ArrayList<>(r._outputs) ) {
                    if( o instanceof MemPhiNode phi ) {
                        for( int i=1; i<phi.nIns(); i++ )
                            if( r.in(i)==prev && phi.in(i)!=null ) return phi.in(i);
                    }
                }
                // No MemPhi for this arm: first mem-using node in the block.
                return firstMemInBlock(headOf(cur));
            }
            if( cur instanceof CallEndNode ce ) {
                for( Node o : ce._outputs )
                    if( o instanceof ProjNode p && p._idx==1 ) return p;
                return null;
            }
            if( cur instanceof CProjNode ) {
                List<CFGNode> nxt = _succ.getOrDefault(cur, List.of());
                if( nxt.size()!=1 ) return null;
                prev = cur; cur = nxt.get(0);
                continue;
            }
            // Any other block head: first mem-using node in its block.
            return firstMemInBlock(headOf(cur));
        }
        return null;
    }

    /** Mem input of the first mem-using data node in block head's
     *  block (Load/Store/Call/Return), or null. */
    private Node firstMemInBlock(CFGNode head) {
        if( head==null ) return null;
        for( Node o : new ArrayList<>(head._outputs) ) {
            if( o instanceof LoadNode || o instanceof StoreNode || o instanceof CallNode || o instanceof ReturnNode ) {
                Node m = o.in(1);
                if( m!=null ) return m;
            }
        }
        return null;
    }

    /** Rewire downstream uses of mem M to the free's mem output, on paths
     *  through the successor block S only. Single pass over a snapshot:
     *  mem is SSA, so replacing a direct use needs no propagation (a use
     *  that defines a new mem value keeps its own node). `keep` is a use
     *  of M that must NOT be rewired -- the synthesized field load of a
     *  Return->CallEnd free: it produces the free's pointer, so it must
     *  keep reading M (rewiring it to memOut would order it after the
     *  free it feeds). Null when there is nothing to keep. */
    private int rewireMem(Node M, Node memOut, CFGNode S, FreeNode free, Node keep) {
        Stats.rewireMemCalls++;
        int n = 0;
        for( Node u : new ArrayList<>(M._outputs) ) {
            Stats.rewireMemUses++;
            if( u==free || u==keep ) continue;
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
                // The free's memOut is only defined on paths through
                // the free's own block. Dominated-by-S alone is not
                // enough: S can be a join Region whose other
                // predecessors never execute the free -- the Phi case,
                // where a Store in the join block consumes the mem on
                // both arms. Rewiring it to memOut makes GCM schedule
                // the free's mem value on a path where it was never
                // produced: _doSchedLate walks an idom chain past the
                // def block to null (NPE in better()). Require the use
                // to be dominated by the free's block as well; a use
                // only reachable via the free's edge satisfies both.
                // (Phi-CEGAR, commit 2: phiuse.smp / phiuse-oneif.smp
                // crashed Eval2 exactly this way before this fix.)
                CFGNode fb = free!=null && free.in(0) instanceof CFGNode fc ? headOf(fc) : null;
                if( fb!=null && dominates(S, ub) && dominates(fb, ub) ) {
                    for( int i=0; i<u.nIns(); i++ )
                        if( u.in(i)==M ) { u.setDef(i, memOut); n++; }
                }
            }
        }
        return n;
    }

    /** Synthesize a load of the field of object `base` that holds
     *  `site`: find a site in base's points-to whose field points-to
     *  contains `site`, and load that field (ctrl, mem, base, offset
     *  built the way the parser builds a member load, then
     *  peepholed so the load gets its type). Returns null when no
     *  field of any site base may point to holds the site -- e.g. the
     *  object is only reachable through a field of a field, or the
     *  points-to is unknown. The caller keeps the load on the
     *  pre-free mem (see rewireMem's `keep`). */
    private Node loadFieldOfSite(Node base, PointsTo.Site site, Node ctrl, Node mem) {
        PointsTo.Points pts = _code._allocation._pointsTo.getPts(base);
        if( pts==null ) return null;
        for( PointsTo.Site s : pts._sites ) {
            if( s._byFld==null ) continue;
            TypeStruct ts = s.type();
            for( int fx=0; fx<s._byFld.length; fx++ ) {
                PointsTo.Points f = s._byFld[fx];
                if( f!=null && f._sites.contains(site) ) {
                    String fname = ts._fields[fx]._fname;
                    int alias = ts._fields[fx]._alias;
                    Node off = new FldOffNode(base, fname, null).peephole();
                    return new LoadNode(null, fname, alias, ctrl, mem, base, off).peephole();
                }
            }
        }
        return null;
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
    private boolean placeableCheck(Node ptr, Node mem, Node ctrlNode) {
        CFGNode fb = ctrlNode instanceof CFGNode c ? headOf(c) : null;
        CFGNode defP = ptr==null ? null : defBlock(ptr);
        CFGNode defM = mem==null ? null : defBlock(mem);
        return fb!=null && defP!=null && dominatesOrEntry(defP, fb)
            && (defM==null || dominatesOrEntry(defM, fb));
    }

    private boolean placeable(SiteRecord rec, CpaFree.Decision d, String edgeText,
                              Node ptr, Node mem, Node ctrlNode) {
        if( placeableCheck(ptr, mem, ctrlNode) ) return true;
        CFGNode fb = ctrlNode instanceof CFGNode c ? headOf(c) : null;
        CFGNode defP = ptr==null ? null : defBlock(ptr);
        CFGNode defM = mem==null ? null : defBlock(mem);
        rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
            "free not placeable here: pointer/mem def does not dominate free block"
            + " (free#" + (fb==null ? -1 : fb._nid)
            + " ptrDef#" + (defP==null ? -1 : defP._nid)
            + " memDef#" + (defM==null ? -1 : defM._nid) + ")", null));
        return false;
    }

    /** Advance-to-dominated-join: the frontier edge (c,s) is not
     *  placeable (the pointer/mem defs do not dominate it), but a free
     *  can still go downstream, at the first edge past s where the
     *  defs DO dominate and no use of the value remains reachable.
     *  Walk forward along single-successor chains (same function, no
     *  use reachable at any step, never out of a loop the edge started
     *  in), and insert at the first placeable edge found. The walk is
     *  bounded by `budget` (total advance steps for this attempt,
     *  shared with recursive attempts). Returns true if a free was
     *  inserted at an advanced edge (the caller then records nothing
     *  for the original edge); false if no advance was possible.
     *  The no-use condition is the conjunction of site may-use (what
     *  the totality checker tests) and value may-use (what the runtime
     *  needs: a use of this pointer after the free is a real
     *  use-after-free even when the checker would pass). */
    private static final int ADV_BUDGET = 32;
    private final Map<Node,Map<CFGNode,Boolean>> _valueMayCache = new IdentityHashMap<>();

    private Map<CFGNode,Boolean> mayUseForValueCached(Node v) {
        return _valueMayCache.computeIfAbsent(v, x -> mayUseForValue(x, null));
    }

    /** tryAdvance, plus an alias entry for the ORIGINAL edge when the
     *  advance succeeds: the free sits at the advanced edge, but the
     *  original edge's ambiguity is resolved by it, so the detector
     *  must see an INSERTED entry under the original edge text. The
     *  alias shares the free (same node, same afterBlock); the
     *  totality checker treats it as the same covering event. */
    private boolean tryAdvanceAliased(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                      CpaFree.Decision d, CFGNode c, CFGNode s, Node ptr,
                                      int budget, String origEdge) {
        int before = rec.frees.size();
        if( !tryAdvance(rec, site, nnn, d, c, s, ptr, budget) ) return false;
        for( int i=before; i<rec.frees.size(); i++ ) {
            InsertedFree f = rec.frees.get(i);
            if( f.status.equals("INSERTED") ) {
                rec.frees.add(new InsertedFree(d, f.free, f.ptr, origEdge, "INSERTED",
                    "advanced to " + f.edge, f.afterBlock));
                break;
            }
        }
        return true;
    }

    private boolean tryAdvance(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                               CpaFree.Decision d, CFGNode c, CFGNode s, Node ptr, int budget) {
        if( budget<=0 || s==null || ptr==null ) return false;
        Map<CFGNode,Boolean> valMay = mayUseForValueCached(ptr);
        Map<CFGNode,Set<PointsTo.Site>> siteMay = _cpa.mayUse();
        Set<CFGNode> seen = new HashSet<>();
        CFGNode cur = s;
        int steps = 0;
        while( steps < budget ) {
            if( cur==null || !seen.add(cur) ) return false;
            List<CFGNode> succs = _succ.getOrDefault(cur, List.of());
            if( succs.size()!=1 ) return false;   // branching: no unique advance
            CFGNode nxt = succs.get(0);
            if( nxt==null || funOf(nxt)!=funOf(s) ) return false;
            if( inLoop(cur) && !inLoop(nxt) ) return false; // never out of the loop
            if( siteMay.getOrDefault(nxt, Set.of()).contains(site) ) return false;
            if( Boolean.TRUE.equals(valMay.get(nxt)) ) return false;
            Node m2 = memAtEdge(cur, nxt, nnn._nid + ":" + cur._nid + "->" + nxt._nid);
            if( m2!=null ) {
                // Free block for edge cur->nxt, by branch shape (same
                // rule insertOnEdge's placeable() uses there): Region
                // or block-head successor takes the free at the end of
                // cur's block; otherwise at the start of nxt's.
                CFGNode fb;
                if( nxt instanceof RegionNode ) fb = headOf(cur);
                else if( nxt.nIns()>0 && nxt.in(0)==cur && cur.blockHead()
                         && !(cur instanceof CallEndNode) ) fb = headOf(cur);
                else fb = headOf(nxt);
                CFGNode defP = defBlock(ptr), defM = defBlock(m2);
                if( defP!=null && dominatesOrEntry(defP, fb)
                    && (defM==null || dominatesOrEntry(defM, fb)) ) {
                    insertSharedOnEdge(rec, site, nnn, d, new Edge(cur, nxt, cur._nid + "->" + nxt._nid),
                                       ptr, budget - steps - 1);
                    return true;
                }
            }
            cur = nxt; steps++;
        }
        return false;
    }

    /** The FIRST free in the chain feeding `cur`: walk back through
     *  ctrlOut CProjs of inserted frees until one whose ctrl input is
     *  `expected`. Returns it, or null. A second free at the same
     *  point must chain BEFORE the first (its ctrl is `expected`, the
     *  first free's ctrl becomes the new ctrlOut); rewiring the
     *  successor to the new ctrlOut instead would bypass -- and
     *  orphan -- the first free. Bounded; chains here are short. */
    private FreeNode chainHead(Node cur, Node expected) {
        for( int i=0; i<16 && cur instanceof CProjNode p
             && p.in(0) instanceof CallEndNode ce
             && ce.in(0) instanceof FreeNode f; i++ ) {
            if( f.in(0)==expected ) return f;
            cur = f.in(0);
        }
        return null;
    }

    /** The FreeNode whose ctrl input is `ctrl`, if one was already
     *  inserted there (scans ctrl's outputs). */
    private FreeNode firstFreeAfter(Node ctrl) {
        for( Node o : ctrl._outputs )
            if( o instanceof FreeNode f && f.in(0)==ctrl ) return f;
        return null;
    }

    /** The ctrlOut CProj (idx 0) of a FreeNode's CallEnd, or null. */
    private CProjNode ctrlOutOf(FreeNode f) {
        for( Node o : f._outputs )
            if( o instanceof CallEndNode ce )
                for( Node p : ce._outputs )
                    if( p instanceof CProjNode cp && cp._idx==0 ) return cp;
        return null;
    }

    /** Control successor of `ctrl`, skipping over a chain of already
     *  inserted frees (their ctrlOuts are not control edges out of
     *  `ctrl` in the pass's _succ graph, so plain uctrl() returns
     *  null once a free sits there). */
    private CFGNode succPastFrees(Node ctrl) {
        Node cur = ctrl;
        for( int i=0; i<16; i++ ) {
            FreeNode f = firstFreeAfter(cur);
            if( f==null ) break;
            CProjNode co = ctrlOutOf(f);
            if( co==null ) return null;
            cur = co;
        }
        return cur instanceof CFGNode c ? c.uctrl() : null;
    }

    /** Chain a new free (ctrlOut/memOut) before an earlier free `old`
     *  (the head of the chain at this point): the old free's ctrl
     *  becomes the new ctrlOut, and its mem input becomes the new
     *  memOut when it consumed the same mem `m` (the old free executes
     *  after the new one, so its memory state is post-new). The
     *  successor keeps the old free's ctrlOut -- it is not rewired. */
    private void chainBefore(FreeNode old, CProjNode ctrlOut, ProjNode memOut, Node m) {
        old.setDef(0, ctrlOut);
        if( old.nIns()>1 && old.in(1)==m ) old.setDef(1, memOut);
    }

    private void insertOnEdge(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                              CpaFree.Decision d, CFGNode c, CFGNode s, String edgeText, Node ptr,
                              int advBudget) {
        Stats.insertOnEdgeCalls++;
        Node M = s==null ? null : memAtEdge(c, s, rec.decision.site._nid + ":" + edgeText);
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
            // An earlier free may already sit at the end of B (its
            // ctrlOut feeds the Return). Chain before it: the new free
            // consumes the mem the old free consumed (term's mem is
            // already the old free's memOut).
            FreeNode chain = chainHead(term.in(0), ctrlFor(B));
            M = chain!=null ? chain.in(1) : term.in(1);
            if( !placeable(rec, d, edgeText, ptr, M, ctrlFor(B)) ) return;
            free = new FreeNode(nnn, ctrlFor(B), M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            if( chain!=null ) chainBefore(chain, ctrlOut, memOut, M);
            else term.setDef(0, ctrlOut);
            S = B; afterBlock = headOf((CFGNode)term);
        } else if( s instanceof RegionNode r ) {
            CFGNode B = c.blockHead() ? c : headOf(c);
            Node freeCtrl = ctrlFor(B);
            int ridx = -1; FreeNode chain = null;
            for( int i=0; i<r.nIns(); i++ ) {
                if( r.in(i)==c ) { ridx = i; break; }
                FreeNode ch = chainHead(r.in(i), freeCtrl);
                if( ch!=null ) { ridx = i; chain = ch; break; }
            }
            if( ridx<0 ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "Region has no input equal to the edge source", null));
                return;
            }
            // Chained: the new free consumes the mem the old free
            // consumed at this edge (the Region's MemPhi input is
            // already the old free's memOut).
            if( chain!=null ) M = chain.in(1);
            if( !placeableCheck(ptr, M, freeCtrl) ) {
                if( tryAdvanceAliased(rec, site, nnn, d, c, s, ptr, advBudget, edgeText) ) return;
                placeable(rec, d, edgeText, ptr, M, freeCtrl);
                return;
            }
            free = new FreeNode(nnn, freeCtrl, M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            if( chain!=null ) chainBefore(chain, ctrlOut, memOut, M);
            else r.setDef(ridx, ctrlOut);
            // The Region's own MemPhi inputs for this predecessor are the
            // edge's mem: they now flow through the free.
            for( Node o : new ArrayList<>(r._outputs) ) {
                if( o instanceof MemPhiNode phi ) {
                    for( int i=1; i<phi.nIns(); i++ )
                        if( r.in(i)==c && phi.in(i)==M ) phi.setDef(i, memOut);
                }
            }
            S = r; afterBlock = r;
        } else if( (s.in(0)==c || chainHead(s.in(0), ctrlFor(c))!=null)
                   && c.blockHead() && !(c instanceof CallEndNode) ) {
            // A CallEnd is a blockHead but tuple-typed: it falls through
            // to the next branch, where the free goes after its CProj.
            // s.in(0) may already be an earlier free's ctrlOut (its
            // ctrl was ctrlFor(c)): chain before it.
            FreeNode chain = chainHead(s.in(0), ctrlFor(c));
            if( chain!=null ) M = chain.in(1);
            if( !placeableCheck(ptr, M, ctrlFor(c)) ) {
                if( tryAdvanceAliased(rec, site, nnn, d, c, s, ptr, advBudget, edgeText) ) return;
                placeable(rec, d, edgeText, ptr, M, ctrlFor(c));
                return;
            }
            free = new FreeNode(nnn, ctrlFor(c), M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            if( chain!=null ) chainBefore(chain, ctrlOut, memOut, M);
            else s.setDef(0, ctrlOut);
            S = headOf(s); afterBlock = S;
        } else if( s.in(0)==c || chainHead(s.in(0), ctrlFor(s))!=null ) {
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
            // projection or CallEnd is defined by. When a free already
            // sits between fc and T, succPastFrees walks past it -- and
            // the chain is that free (firstFreeAfter(fc)), NOT one
            // found from s.in(0): the first free's splice left the
            // edge (c,s) itself untouched (s.in(0)==c still holds).
            FreeNode chain = firstFreeAfter(fc);
            if( chain==null ) chain = chainHead(s.in(0), fc);
            CFGNode T = succPastFrees(fc);
            if( T==null ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "successor block has no control successor", null));
                return;
            }
            if( chain!=null ) M = chain.in(1);
            if( !placeableCheck(ptr, M, fc) ) {
                if( tryAdvanceAliased(rec, site, nnn, d, c, s, ptr, advBudget, edgeText) ) return;
                placeable(rec, d, edgeText, ptr, M, fc);
                return;
            }
            free = new FreeNode(nnn, fc, M, ptr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            boolean rewired = false;
            if( chain!=null ) { chainBefore(chain, ctrlOut, memOut, M); rewired = true; }
            else if( T instanceof RegionNode tr ) {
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
        } else if( c instanceof ReturnNode && s instanceof CallEndNode ) {
            // Cross-function edge (CEGAR crossFun): the callee returns,
            // the caller continues. The free goes at the start of the
            // caller's block after the call: ctrl is the CallEnd's
            // CProj0, and the call's successor takes the free's ctrl
            // output. The mem is the call's mem output (memAtEdge
            // case 0). The pointer is the caller's value for the site:
            // the returned object itself (factory case: the call
            // result carries the site) or a field of it (buffer case:
            // the site is stored into a field of the returned object,
            // so the field must be loaded -- the caller holds no node
            // for the buffer).
            Node fc = ctrlFor(s);
            // An earlier free may sit between fc and T: chain before it.
            FreeNode chain = firstFreeAfter(fc);
            CFGNode T = succPastFrees(fc);
            if( T==null ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "successor block has no control successor", null));
                return;
            }
            Node base = null;
            for( Node o : s._outputs )
                if( o instanceof ProjNode p && p._idx==2 ) { base = p; break; }
            Node fieldPtr = null;
            Node keep = null;
            if( base!=null ) {
                PointsTo.Points bp = _code._allocation._pointsTo.getPts(base);
                if( bp!=null && bp._sites.contains(site) ) fieldPtr = base;
                else {
                    fieldPtr = loadFieldOfSite(base, site, fc, M);
                    if( fieldPtr!=null ) keep = fieldPtr;
                }
            }
            if( fieldPtr==null ) {
                rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                    "cross-function edge: no field of the returned object holds this site (needs field-load synthesis)", null));
                return;
            }
            if( chain!=null ) M = chain.in(1);
            if( !placeable(rec, d, edgeText, fieldPtr, M, fc) ) return;
            free = new FreeNode(nnn, fc, M, fieldPtr).init();
            cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
            ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
            memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
            boolean rewired = false;
            if( chain!=null ) { chainBefore(chain, ctrlOut, memOut, M); rewired = true; }
            else if( T instanceof RegionNode tr ) {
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
            int nrew = rewireMem(M, memOut, S, free, keep);
            rec.frees.add(new InsertedFree(d, free, fieldPtr, edgeText, "INSERTED",
                "cross-function return edge; mem=#"+M._nid+" rewired "+nrew+" uses"
                + (keep!=null ? "; field load #"+keep._nid+" synthesized" : ""), afterBlock));
            return;
        } else {
            rec.frees.add(new InsertedFree(d, null, null, edgeText, "SKIPPED",
                "successor ctrl input is not the edge source (s.in(0)#"+(s.nIns()>0 && s.in(0)!=null ? s.in(0)._nid : -1)+")", null));
            return;
        }
        int nrew = rewireMem(M, memOut, S, free, null);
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
        Node freeCtrl = ctrlFor(B);
        CFGNode S0 = B.uctrl();
        FreeNode chain = null;
        if( S0==null ) {
            // An earlier free may sit between B and its successor (its
            // ctrlOut feeds the successor, so B.uctrl() is null).
            chain = firstFreeAfter(freeCtrl);
            if( chain!=null ) S0 = succPastFrees(freeCtrl);
        }
        if( S0==null ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "block has no control successor", null));
            return;
        }
        // Chained: the new free consumes the mem the old free consumed
        // at this point (the successor's mem is already the old free's
        // memOut).
        if( chain!=null ) M = chain.in(1);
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
        if( !placeable(rec, d, label, ptr, M, freeCtrl) ) return;
        FreeNode free = new FreeNode(nnn, freeCtrl, M, ptr).init();
        CallEndNode cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
        CProjNode ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
        ProjNode memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
        boolean rewired = false;
        if( chain!=null ) { chainBefore(chain, ctrlOut, memOut, M); rewired = true; }
        else if( succ instanceof RegionNode r0 ) {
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
        int nrew = rewireMem(M, memOut, headOf(succ), free, null);
        rec.frees.add(new InsertedFree(d, free, ptr, label, "INSERTED",
            "unused value; mem=#"+M._nid+" rewired "+nrew+" uses", headOf(succ)));
    }

    /** The pointer value a use statement uses: the statement itself
     *  when IT is the pointer value carrying the site (e.g. the
     *  allocation's Proj0, a call-result Proj, a Phi), else its
     *  pointer operand. Using the raw input for a Proj/Phi use would
     *  free the wrong node (the New, or one Phi arm). */
    private Node ptrForUseStmt(Node u, PointsTo.Site site) {
        if( u._type instanceof TypeMemPtr ) {
            PointsTo.Points p = _code._allocation._pointsTo.getPts(u);
            if( p!=null && p._sites.contains(site) ) return u;
        }
        return ptrOperand(u, site);
    }

    /** Statement-level fallback: the edge attempts placed no free for
     *  this site. For each block of the site's function holding uses,
     *  free at the end of the block after the last use statement --
     *  with that statement's mem value (memAfter) and its pointer
     *  operand, both available at the use's block by construction
     *  (the edge path failed exactly because its Phi-input pointer /
     *  edge mem were not available at the successor block). Gated by
     *  CpaStmt.useReachableAfterStmt: no use of the site after the
     *  last use, in the block or reachable from its successors.
     *
     *  The free's ctrl is the block head (insertAtBlockEnd placement),
     *  so it executes after every statement in the block; the
     *  statement-level precision is in WHICH block (a use block whose
     *  last use is dead after it) and in the mem (memAfter(last use)),
     *  not in a mid-block ctrl position (this IR has no mid-block
     *  control edge). GCM orders the free after the last use via the
     *  mem chain -- and, when the last use is a Load whose mem is
     *  merely passed through, via find_anti_dep: the free is a call,
     *  so the load has an anti-dependency on it. No in-block mem
     *  rewire is done: a later Store consuming the same mem is a
     *  different object and may run either side of the free; rewiring
     *  it to memOut would order it after the free, which is harmless
     *  for a Store but would be a use-after-free for a use of an
     *  aliasing value in the shared-free case. rewireMem handles the
     *  downstream mem, as for edge frees. */
    private void insertAfterLastUse(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                    CpaFree.Decision d, FunNode siteFun) {
        CpaStmt st = _cpa.stmt();
        if( st==null || siteFun==null ) return;
        List<CFGNode> blocks = new ArrayList<>(st.useBlocks(site));
        blocks.sort(Comparator.comparingInt(b -> b._nid));
        int dbgBlocks=0, dbgGate=0, dbgPtrMem=0, dbgTried=0;
        for( CFGNode head : blocks ) {
            if( funOf(head)!=siteFun ) continue;
            dbgBlocks++;
            Node u = st.lastUseStmt(site, head);
            if( u==null ) continue;
            if( st.useReachableAfterStmt(site, head, u) ) { dbgGate++; continue; }
            Node ptr = ptrForUseStmt(u, site);
            Node mem = st.memAfter(u);
            if( ptr==null || mem==null ) { dbgPtrMem++; continue; }
            dbgTried++;
            insertSharedAfterStmt(rec, site, nnn, d, head, u, ptr, mem);
        }
        if( System.getenv("CPA_DEBUG")!=null )
            System.err.println("CPA_DEBUG stmt-fallback site#"+nnn._nid+" useBlocksInFun="+dbgBlocks
                +" gateBlocked="+dbgGate+" nullPtrMem="+dbgPtrMem+" tried="+dbgTried);
        _stmtGate.put(nnn._nid, new int[]{dbgBlocks, dbgGate, dbgPtrMem});
    }

    /** Shared-free dedup for statement frees, mirroring
     *  insertSharedAtBlockEnd: one FreeNode per (pointer value,
     *  block). The gate passing for this site makes the TIMING safe
     *  (the free sits at the block's end, after every in-block
     *  statement including this site's last use, and no use of this
     *  site is reachable after the block) -- but timing was never
     *  the whole question: if the pointer is a merged value and a
     *  co-existing site shares the free, one object still goes
     *  uncovered. Hence the same own-pointer preference, and the
     *  same audit for what remains shared. */
    private void insertSharedAfterStmt(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                       CpaFree.Decision d, CFGNode head, Node u, Node ptr, Node mem) {
        Node own = ownPtrIfMerged(site, nnn, ptr, headOf(head));
        Node merged = ptr;
        if( own!=null ) ptr = own;
        String key = "stmt@" + head._nid;
        Map<String,InsertedFree> byEdge = _sharedFrees.computeIfAbsent(ptr, k -> new HashMap<>());
        InsertedFree shared = byEdge.get(key);
        if( shared!=null ) {
            InsertedFree f = new InsertedFree(d, shared.free, ptr, shared.edge, "INSERTED",
                "shared statement free at block end (first inserted for this value)", shared.afterBlock);
            f.afterStmt = shared.afterStmt;
            rec.frees.add(f);
            return;
        }
        int before = rec.frees.size();
        insertAfterStmt(rec, site, nnn, d, head, u, ptr, mem);
        if( own!=null ) noteOwnPtr(rec, before, merged, own);
        if( rec.frees.size()>before ) {
            InsertedFree added = rec.frees.get(rec.frees.size()-1);
            if( added.status.equals("INSERTED") ) byEdge.put(key, added);
        }
    }

    /** Free at the end of block `head`, after last-use statement `u`:
     *  the statement-level fallback (see insertAfterLastUse). The
     *  splice mirrors insertAtBlockEnd (successors resolved before
     *  the free is created; chaining past an earlier free at the same
     *  point; placeable check; rewireMem downstream), but the mem is
     *  memAfter(u) and the pointer is u's pointer operand. */
    private void insertAfterStmt(SiteRecord rec, PointsTo.Site site, NewNode nnn,
                                 CpaFree.Decision d, CFGNode head, Node u, Node ptr, Node mem) {
        String label = "stmt@" + head._nid;
        if( head==null ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "no block for value", null));
            return;
        }
        Node freeCtrl = ctrlFor(head);
        CFGNode S0 = head.uctrl();
        FreeNode chain = null;
        if( S0==null ) {
            // An earlier free may sit between the block and its
            // successor (its ctrlOut feeds the successor, so uctrl()
            // is null).
            chain = firstFreeAfter(freeCtrl);
            if( chain!=null ) S0 = succPastFrees(freeCtrl);
        }
        if( S0==null ) {
            rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                "block has no control successor", null));
            return;
        }
        // Chained: the new free consumes the mem the old free consumed
        // at this point.
        if( chain!=null ) mem = chain.in(1);
        CFGNode succ = S0;
        Node succCtrl = head;
        if( succ == freeCtrl ) {
            succ = S0.uctrl();
            succCtrl = S0;
            if( succ==null ) {
                rec.frees.add(new InsertedFree(d, null, null, label, "SKIPPED",
                    "successor block has no control successor", null));
                return;
            }
        }
        if( !placeable(rec, d, label, ptr, mem, freeCtrl) ) return;
        FreeNode free = new FreeNode(nnn, freeCtrl, mem, ptr).init();
        CallEndNode cend = new CallEndNode(free, TypeRPC.constant(_code.rpc("free"))).init();
        CProjNode ctrlOut = new CProjNode(cend, 0, ScopeNode.CTRL).init();
        ProjNode memOut = new ProjNode(cend, 1, ScopeNode.MEM0).init();
        boolean rewired = false;
        if( chain!=null ) { chainBefore(chain, ctrlOut, memOut, mem); rewired = true; }
        else if( succ instanceof RegionNode r0 ) {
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
        int nrew = rewireMem(mem, memOut, headOf(succ), free, null);
        InsertedFree f = new InsertedFree(d, free, ptr, label, "INSERTED",
            "free after last use "+u.getClass().getSimpleName()+"#"+u._nid
            + "; mem=#"+mem._nid+" rewired "+nrew+" uses", headOf(succ));
        f.afterStmt = u;
        rec.frees.add(f);
    }

    // ---- shared-free audit -------------------------------------------
    //
    // Own-pointer preference (ownPtrIfMerged) splits the sharing
    // that is placeable per object. What remains shared is sound
    // only if the credited sites cannot co-exist at the free: one
    // execution of free(merged) reclaims exactly one object, so if
    // two credited objects can both be live there, at least one is
    // uncovered no matter which one the value denotes -- and
    // crediting both is the false pass this audit exists to kill.
    // Co-existence is judged conservatively (a false SHARED-FREE
    // failure is honest; a false pass is not):
    //   - one site definitely allocated at the free (its allocation
    //     block dominates the free block) and the other may have
    //     allocated on some path to the free, or
    //   - both allocations in one function with one dominating the
    //     other (or the same block): whenever the dominated site
    //     allocated, the other already had -- this catches two
    //     sites allocated together inside one branch, neither of
    //     which dominates the join free, and two sites in one
    //     factory where only one object is returned.
    // Exclusive-branch Phi arms satisfy neither (neither allocation
    // dominates the other or the join), and factory sites in
    // different functions satisfy neither, so the sound sharing
    // those cases rely on is untouched.
    //
    // The second rule covers the partial split own-pointer
    // preference can create: site A now frees its own pointer,
    // site B still frees the merged value, and that value may
    // denote A's object -- a double free on exactly the paths
    // where it does, so B's free cannot be credited as covering B
    // while A co-exists and is separately freed: the pass cannot
    // prove the value denotes B rather than A. (Restricted to A
    // having an own-pointer free, so a
    // merged value whose points-to merely over-approximates a
    // site covered some other way does not trip it.)

    /** Site nid -> SHARED-FREE totality failure text. Computed by
     *  auditSharedFrees on the pre-checkpoint CFG views (dominance
     *  and reachability are insertion-time facts; checkTotality
     *  rebuilds _succ over the transformed graph). */
    private final Map<Integer,String> _sharedFreeFailures = new HashMap<>();

    private CFGNode allocBlockOf(SiteRecord rec) {
        return cfgOf((NewNode)rec.decision.site);
    }

    /** Can objects of both sites be live at freeBlock? See the
     *  audit comment above for the two shapes and why they are
     *  stated this way. */
    private boolean mayCoExist(SiteRecord a, SiteRecord b, CFGNode freeBlock) {
        CFGNode ab = allocBlockOf(a), bb = allocBlockOf(b);
        if( ab==null || bb==null || freeBlock==null ) return false;
        boolean aDefinite = dominates(ab, freeBlock);
        boolean bDefinite = dominates(bb, freeBlock);
        if( aDefinite && reaches(bb, freeBlock) ) return true;
        if( bDefinite && reaches(ab, freeBlock) ) return true;
        if( funOf(ab)!=null && funOf(ab)==funOf(bb)
                && (ab==bb || dominates(ab, bb) || dominates(bb, ab))
                && reaches(ab, freeBlock) && reaches(bb, freeBlock) )
            return true;
        return false;
    }

    private void auditSharedFrees() {
        // FreeNode -> credited site records (one entry per site;
        // alias records for advanced frees name the same site).
        Map<FreeNode,Map<SiteRecord,InsertedFree>> byFree = new IdentityHashMap<>();
        Map<PointsTo.Site,SiteRecord> bySite = new IdentityHashMap<>();
        // Sites with an own-pointer free: a free whose pointer
        // points to exactly that site, so that object is definitely
        // reclaimed by that free on paths reaching it.
        Set<SiteRecord> ownFreed = Collections.newSetFromMap(new IdentityHashMap<>());
        for( SiteRecord rec : _sites ) {
            if( rec.site!=null ) bySite.put(rec.site, rec);
            for( InsertedFree f : rec.frees ) {
                if( !f.status.equals("INSERTED") || f.free==null || f.oldInstance
                        || f.residualized )
                    continue;
                byFree.computeIfAbsent(f.free, k -> new IdentityHashMap<>())
                      .putIfAbsent(rec, f);
                if( f.ptr!=null ) {
                    PointsTo.Points p = _code._allocation._pointsTo.getPts(f.ptr);
                    if( p!=null && p._sites.size()==1 && p._sites.contains(rec.site) )
                        ownFreed.add(rec);
                }
            }
        }
        for( var e : byFree.entrySet() ) {
            FreeNode free = e.getKey();
            List<SiteRecord> owners = new ArrayList<>(e.getValue().keySet());
            InsertedFree sample = e.getValue().values().iterator().next();
            // The free's block from its CTRL input, never cfgOf(free):
            // cfgOf walks every input, and the pointer input leads
            // into whichever branch arm defined the merged value --
            // a block the other site's allocation cannot reach, which
            // would make co-existing sites look exclusive.
            Node ctrl = free.in(0);
            // Through any chain of earlier inserted frees at the
            // same point (their ctrlOut is this free's ctrl) to the
            // original control node: a chained free's ctrl is a
            // CProj of a CallEnd of a FreeNode, none of which is a
            // block in _succ, so dominance/reachability against it
            // would vacuously fail.
            while( true ) {
                if( ctrl instanceof CProjNode cp
                        && cp.in(0) instanceof CallEndNode ce
                        && ce.in(0) instanceof FreeNode f ) ctrl = f.in(0);
                else if( ctrl instanceof CallEndNode ce
                        && ce.in(0) instanceof FreeNode f ) ctrl = f.in(0);
                else break;
            }
            if( ctrl instanceof CProjNode cp ) ctrl = cp.in(0);
            CFGNode freeBlock = ctrl instanceof CFGNode c ? headOf(c) : null;
            String where = "free of merged value #"
                + (sample.ptr==null ? -1 : sample.ptr._nid)
                + " at edge " + sample.edge;
            if( System.getenv("CPA_DEBUG")!=null )
                System.err.println("CPA_DEBUG auditSharedFrees free#"+free._nid
                    +" owners="+owners.stream().map(r -> r.decision.site._nid).toList()
                    +" ptr=#"+(sample.ptr==null ? -1 : sample.ptr._nid)
                    +" ptrPts="+(sample.ptr==null ? null
                        : _code._allocation._pointsTo.getPts(sample.ptr))
                    +" freeBlock=#"+(freeBlock==null ? -1 : freeBlock._nid)
                    +" ownFreed="+ownFreed.stream().map(r -> r.decision.site._nid).toList());
            // Rule 1: one free credited to co-existing sites.
            for( int i=0; i<owners.size(); i++ )
                for( int j=i+1; j<owners.size(); j++ ) {
                    SiteRecord a = owners.get(i), b = owners.get(j);
                    if( !mayCoExist(a, b, freeBlock) ) continue;
                    String msg = "SHARED-FREE: one " + where
                        + " is credited to co-existing sites new#"
                        + a.decision.site._nid + " and new#"
                        + b.decision.site._nid
                        + "; freeing the merged value reclaims one object,"
                        + " so the other is uncovered (per-object free not"
                        + " placeable for at least one of them)";
                    _sharedFreeFailures.putIfAbsent(a.decision.site._nid, msg);
                    _sharedFreeFailures.putIfAbsent(b.decision.site._nid, msg);
                }
            // Rule 2: partial split -- this merged free may denote
            // a co-existing site that already has its own free.
            if( sample.ptr==null ) continue;
            PointsTo.Points pts = _code._allocation._pointsTo.getPts(sample.ptr);
            if( pts==null || pts._sites.size()<2 ) continue;
            for( PointsTo.Site s : pts._sites ) {
                SiteRecord other = bySite.get(s);
                if( other==null || owners.contains(other)
                        || !ownFreed.contains(other) ) continue;
                for( SiteRecord owner : owners ) {
                    if( !mayCoExist(owner, other, freeBlock) ) continue;
                    _sharedFreeFailures.putIfAbsent(owner.decision.site._nid,
                        "SHARED-FREE: " + where + " may denote new#"
                        + other.decision.site._nid
                        + ", which co-exists with new#"
                        + owner.decision.site._nid
                        + " and already has its own inserted free; crediting"
                        + " this free to new#" + owner.decision.site._nid
                        + " risks freeing new#" + other.decision.site._nid
                        + " twice and leaving new#" + owner.decision.site._nid
                        + " uncovered (per-object free not placeable for it)");
                }
            }
        }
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
        // Guarded may-use (CpaFree's CpaStmt fixpoint, pre-insertion):
        // rule (2) reads it where available, since frees are now
        // placed via the guarded frontier. Falls back per-block to
        // plain may-use when a block is absent (it never is for
        // original blocks; the fallback is belt-and-braces).
        Map<CFGNode,Set<PointsTo.Site>> gmay = _cpa.guardedMayUse();
        for( SiteRecord rec : _sites ) {
            String label = "new#"+rec.decision.site._nid;
            NewNode nnn = (NewNode)rec.decision.site;
            CFGNode allocBlock = cfgOf(nnn);
            if( allocBlock==null ) { t.fail(label, "LEAK: no block for allocation"); continue; }
            // Retained site: no free was inserted, by design -- the
            // object may be used by the retaining side at times this
            // CFG does not contain, so totality cannot pass.  Named
            // failure, not a LEAK: nothing was skipped by accident,
            // and no CEGAR refinement can refine a retention boundary
            // away (only a non-retention proof for the boundary could).
            if( "RETAINED".equals(rec.status) ) {
                t.fail(label, "RETAINED: no free inserted; " + rec.decision.reason);
                continue;
            }
            // Residualized site: coverage is a per-instance counter
            // fact, not a path fact, so the rules below cannot verify
            // it and would false-positive (guarded free in a loop,
            // may-use true after it, free reachable again). Verify
            // the transition discipline structurally instead and say
            // so by name -- RESIDUALIZED-TOTAL, not a path PASS.
            if( "RESIDUALIZED".equals(rec.status) ) {
                ResidualPlan plan = _residualBySite.get(nnn._nid);
                boolean discipline = plan!=null
                    && plan.abandonments==plan.containerStores
                    && plan.freshIns+plan.copyIns<=plan.containerStores
                    && plan.terminalTraversals>=1
                    && plan.guardedFrees.size()
                        == plan.abandonments+plan.terminalTraversals;
                if( discipline )
                    t.pass(label, "RESIDUALIZED-TOTAL (copiesInContainer counter check: "
                        + plan.abandonments + " abandonmentTransition(s) + "
                        + plan.terminalTraversals + " terminal traversal(s), "
                        + plan.guardedFrees.size() + " guarded free(s); "
                        + "structural verification, not path coverage)");
                else
                    t.fail(label, "RESIDUALIZED-INCOMPLETE: counter discipline "
                        + "does not cover every container transition");
                continue;
            }
            // Shared-free audit: the covering free this site was
            // credited with cannot cover every object credited to
            // it (or may re-free a co-existing site's object), so
            // coverage by that free is not evidence of totality.
            // Named failure, checked before the factory branch for
            // the same reason: a factory site's shared call-result
            // free is exactly where this accounting used to pass.
            String sharedFree = _sharedFreeFailures.get(nnn._nid);
            if( sharedFree!=null ) {
                t.fail(label, sharedFree);
                continue;
            }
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
            // without passing a covering free / reclamation? For a
            // CEGAR cross-function site, a Return of the allocating
            // function from which the site may still be used is a
            // transfer into the callers, not an exit.
            String leak = coverageLeak(allocBlock, freeBlocks, reclaimBlocks, rec.site, may,
                _refs.crossFun.contains(nnn._nid));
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
            // Reads GUARDED may-use where available (see above): a use
            // reachable only under a contradictory guard does not block
            // a free the guarded frontier authorized. CEGAR OLD-instance
            // frees are exempt: they free the PREVIOUS instance (the
            // loop-carried Phi), whose own may-use ended when it was
            // superseded; the site-level may map cannot see per-instance
            // death, so the rule is stated per abstract site and would
            // false-positive on them.
            boolean badUse = false;
            for( InsertedFree f : rec.frees ) {
                if( !f.status.equals("INSERTED") || f.oldInstance ) continue;
                if( f.afterBlock!=null && rec.site!=null ) {
                    Set<PointsTo.Site> mayAt = (gmay!=null && gmay.containsKey(f.afterBlock))
                        ? gmay.get(f.afterBlock)
                        : may.getOrDefault(f.afterBlock, Set.of());
                    if( mayAt.contains(rec.site) ) {
                        t.fail(label, "FREE-BEFORE-USE: may-use still true after free at edge "+f.edge);
                        badUse = true;
                        break;
                    }
                }
            }
            if( badUse ) continue;
            // (2b) Statement-free audit: for a free placed after a
            // last-use statement, re-run the insertion gate from the
            // pre-insertion CpaStmt order: the site's last use in the
            // free's block must have no use after it (in the block or
            // reachable from its successors). The free sits at the
            // block's end, after every in-block statement, so in-block
            // uses are before it by construction; this audits the gate
            // itself -- including the shared-free case, where the
            // recorded afterStmt is the owner's last use, not this
            // site's, hence the recomputation per site.
            if( _cpa.stmt()!=null ) {
                boolean badStmt = false;
                for( InsertedFree f : rec.frees ) {
                    if( !f.status.equals("INSERTED") || f.afterStmt==null ) continue;
                    CFGNode hb = cfgOf(f.afterStmt);
                    if( hb==null ) continue;
                    Node last = _cpa.stmt().lastUseStmt(rec.site, hb);
                    if( last!=null && _cpa.stmt().useReachableAfterStmt(rec.site, hb, last) ) {
                        t.fail(label, "FREE-BEFORE-USE (stmt): use of this site reachable after last use "
                            + last.getClass().getSimpleName()+"#"+last._nid+" in block #"+hb._nid
                            + " (free after "+f.afterStmt.getClass().getSimpleName()+"#"+f.afterStmt._nid+")");
                        badStmt = true;
                        break;
                    }
                }
                if( badStmt ) continue;
            }
            // (3) No double free on any path: from a free's after-block,
            // another free of the same site is reachable only after a
            // fresh allocation of the site. CEGAR OLD-instance frees
            // are exempt as sources: an OLD free frees a different
            // instance than the MR free that follows it, so reaching
            // the MR free from an OLD free's after-block is not a
            // double free (the per-instance argument lives in
            // insertOldFree's guard, not here).
            for( InsertedFree f : rec.frees ) {
                if( !f.status.equals("INSERTED") || f.free==null || f.afterBlock==null || f.oldInstance ) continue;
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
            Map<CFGNode,Boolean> vmay = mayUseForValue(v, null);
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
                        + " (afterBlock#"+f.afterBlock._nid+" reachableUses:"+ub+")");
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
        return coverageLeakNodes(allocBlock, freeBlocks, reclaimBlocks, null, null, false);
    }

    /** Same, with the CEGAR cross-function transfer rule: when
     *  `crossFun` is true, a Return of the allocating function from
     *  which the site may still be used (`may`) is a TRANSFER, not an
     *  exit -- the object outlives the function, so the search
     *  continues into the callers (via Return->CallEnd edges) instead
     *  of reporting a leak there. A Return where the site is dead
     *  stays an exit. Note the checker is per-site over a flat CFG:
     *  a path that wanders up the call chain can be "covered" by a
     *  free in an unrelated caller for a different instance of the
     *  same site; that imprecision is the same class as the
     *  factory-transfer guard's recursive-factory caveat, and is
     *  called out in the port notes rather than fixed here. */
    private List<CFGNode> coverageLeakNodes(CFGNode allocBlock, Set<CFGNode> freeBlocks,
                                            Set<CFGNode> reclaimBlocks, PointsTo.Site site,
                                            Map<CFGNode,Set<PointsTo.Site>> may, boolean crossFun) {
        FunNode fun = funOf(allocBlock);
        Set<CFGNode> seen = new HashSet<>();
        List<CFGNode> leaks = new ArrayList<>();
        Deque<CFGNode> work = new ArrayDeque<>(List.of(allocBlock));
        while( !work.isEmpty() ) {
            CFGNode b = work.pop();
            Stats.coverageVisits++;
            if( !seen.add(b) ) continue;
            if( freeBlocks.contains(b) || reclaimBlocks.contains(b) ) continue; // covered here
            if( b instanceof ReturnNode && funOf(b)==fun ) {
                if( crossFun && site!=null && may!=null
                    && may.getOrDefault(b, Set.of()).contains(site) ) {
                    // Transfer: continue into the callers.
                    for( CFGNode s : _succ.getOrDefault(b, List.of()) ) work.add(s);
                    continue;
                }
                leaks.add(b); continue;
            }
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

    /** Same, with the CEGAR cross-function transfer rule (see
     *  coverageLeakNodes). */
    private String coverageLeak(CFGNode allocBlock, Set<CFGNode> freeBlocks,
                                Set<CFGNode> reclaimBlocks, PointsTo.Site site,
                                Map<CFGNode,Set<PointsTo.Site>> may, boolean crossFun) {
        List<CFGNode> leaks = coverageLeakNodes(allocBlock, freeBlocks, reclaimBlocks, site, may, crossFun);
        CFGNode b = leaks.isEmpty() ? null : leaks.get(0);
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
            // Reaching the allocation block itself counts as passing
            // the allocation: a free in that block frees the fresh
            // instance (this matters for CEGAR OLD-instance frees,
            // which sit in the allocation's own block, and for the
            // fallback free right after an allocation).
            if( !passed && b!=start && freeBlocks.contains(b) ) return true;
            for( CFGNode s : _succ.getOrDefault(b, List.of()) )
                work.add(new State(s, passed));
        }
        return false;
    }

    // ---- CEGAR driver ------------------------------------------------

    /** Collect a run's failures as counterexamples: one per failing
     *  site, keyed by the failure class the loop can act on. The
     *  site nid comes from the per-site verdict label ("new#N"); the
     *  detail carries the per-edge notes (for NO_MEM) or the failure
     *  message. */
    private static List<Counterexample> extractCounterexamples(RunResult r) {
        List<Counterexample> out = new ArrayList<>();
        for( SiteRecord s : r.sites ) {
            String label = "new#"+s.decision.site._nid;
            String verdict = r.totality.perSite.get(label);
            if( verdict==null || verdict.startsWith("TOTAL") || verdict.startsWith("UNCHECKED") ) continue;
            String kind;
            String detail = verdict;
            if( verdict.startsWith("RETAINED") ) kind = "RETAINED";
            else if( verdict.startsWith("SHARED-FREE") ) kind = "SHARED_FREE";
            else if( verdict.contains("LOOP-INSTANCE") ) kind = "LOOP_INSTANCE";
            else if( verdict.contains("FREE-BEFORE-USE") ) kind = "FREE_BEFORE_USE";
            else if( verdict.contains("DOUBLE-FREE") ) kind = "DOUBLE_FREE";
            else if( verdict.contains("LEAK") ) {
                // Classify the LEAK by the site's own record: a SKIPPED
                // site with no in-function frontier edge is a
                // cross-function counterexample; a site whose edges
                // were all skipped needs the per-edge reasons.
                if( s.reclamationNote!=null
                    && s.reclamationNote.contains("no in-function frontier edge") )
                    kind = "NO_FRONTIER";
                else if( s.frees.stream().anyMatch(f -> f.status.equals("SKIPPED")
                        && f.detail!=null && f.detail.contains("no mem value found at edge")) )
                    kind = "NO_MEM";
                else if( s.frees.stream().anyMatch(f -> f.status.equals("SKIPPED")
                        && f.detail!=null && f.detail.contains("not placeable here")) )
                    kind = "NOT_PLACEABLE";
                else kind = "LEAK";
            } else kind = "OTHER";
            // For NO_MEM, carry the failing edges so the loop can
            // refine exactly those (siteNid:edgeText keys).
            if( kind.equals("NO_MEM") ) {
                for( InsertedFree f : s.frees ) {
                    if( f.status.equals("SKIPPED") && f.detail!=null
                        && f.detail.contains("no mem value found at edge") )
                        out.add(new Counterexample(s.decision.site._nid, "NO_MEM", f.edge));
                }
            } else {
                out.add(new Counterexample(s.decision.site._nid, kind, detail));
            }
        }
        // Factory-value failures: the site-level verdict may be a
        // call-result LEAK / FREE-BEFORE-USE naming a value; the
        // refinement for those is valueCrossFun on the value nid.
        // They surface in the site verdict detail as "value #N".
        for( Counterexample c : new ArrayList<>(out) ) {
            if( (c.kind().equals("FREE_BEFORE_USE") || c.kind().equals("LEAK"))
                && c.detail().contains("call-result value #") ) {
                int i = c.detail().indexOf("call-result value #") + "call-result value #".length();
                int j = i;
                while( j<c.detail().length() && Character.isDigit(c.detail().charAt(j)) ) j++;
                try {
                    int vnid = Integer.parseInt(c.detail().substring(i, j));
                    out.add(new Counterexample(vnid, "VALUE_" + c.kind(), c.detail()));
                } catch( NumberFormatException ignored ) {}
            }
        }
        return out;
    }

    /** Targeted refinements for a run's counterexamples. Returns the
     *  refinements to ADD (the caller accumulates them); empty means
     *  no refinement applies to any remaining failure and the loop
     *  stops. */
    private static Refinements selectRefinements(List<Counterexample> cexs) {
        Refinements refs = new Refinements();
        for( Counterexample c : cexs ) {
            switch( c.kind() ) {
            case "NO_FRONTIER", "LEAK" -> refs.crossFun.add(c.siteNid());
            case "NO_MEM" -> refs.memEdges.add(c.siteNid() + ":" + c.detail());
            case "LOOP_INSTANCE" -> refs.oldFree.add(c.siteNid());
            case "NOT_PLACEABLE" -> refs.crossFun.add(c.siteNid());
            case "VALUE_FREE_BEFORE_USE", "VALUE_LEAK" -> refs.valueCrossFun.add(c.siteNid());
            case "FREE_BEFORE_USE" -> {
                // A site-level free-before-use with no value in the
                // detail: the free sits on a frontier edge in the
                // wrong function -- cross-function placement may put
                // it where the value actually dies.
                refs.crossFun.add(c.siteNid());
            }
            default -> { /* DOUBLE_FREE, RETAINED, SHARED_FREE, OTHER: no targeted
                            refinement. RETAINED in particular must never be
                            refined into a free -- only a non-retention proof
                            could do that; SHARED_FREE likewise needs a
                            per-object placement proof, not a knob. */ }
            }
        }
        return refs;
    }

    /** Edge-targeted refinements for a run's ambiguity enumeration:
     *  a refinable PHI_DISAGREE edge (pure join Phi, per the
     *  detector) becomes a phiJoin key for the next iteration. Other
     *  causes need no knob: NO_MEM_IF is always-on (the
     *  predecessor-walk mem, not a refinement); GUARD measured zero
     *  on every program tried, so no literal-split code exists (if it
     *  ever measures non-zero, the split applies only when the
     *  distinguishing If dominates the edge, else UNREFINABLE);
     *  LOOP_CARRIED / FIELD_LOAD / CTRL_SHAPE are unrefinable by
     *  edge splitting and counted only -- LOOP_CARRIED keeps the
     *  existing OLD-instance path via selectRefinements. */
    private static Refinements selectEdgeRefinements(RunResult r) {
        Refinements refs = new Refinements();
        if( r.ambiguity!=null )
            for( CpaEdgeAmbiguity.AmbiguousEdge e : r.ambiguity.edges() )
                if( e.cause()==CpaEdgeAmbiguity.Cause.PHI_DISAGREE && e.refinable() )
                    refs.phiJoin.add(e.siteNid() + ":" + e.edge());
        return refs;
    }

    /** Phi-predicate refinements for a run: the candidate sites
     *  (discovered predicate + a SKIPPED frontier edge classifying
     *  NOT_USE under it) become phiPred keys for the next iteration,
     *  enabling the downstream-consumer mem lookup (memAtEdge case 5)
     *  on those sites' edges. No graph work here -- classification
     *  happened inside the pass (discoverPhiPredicates), where the
     *  CFG views are live. */
    private static Refinements selectPhiPred(RunResult r) {
        Refinements refs = new Refinements();
        refs.phiPred.addAll(r.phiPredCandidates);
        return refs;
    }

    /** One CEGAR run: a fresh CodeGen per iteration (so node ids are
     *  stable and refinements keyed by nid stay valid), analysis +
     *  insertion + totality each time, refining on the failures (and,
     *  since edge-CEGAR, on the ambiguity enumeration: refinable
     *  PHI_DISAGREE edges become phiJoin keys via
     *  selectEdgeRefinements). Returns the LAST iteration's result
     *  (with its iteration index and counterexample list attached). */
    private static RunResult runCegar(String src, long arg, String sysdir, int mode, boolean graph) throws Exception {
        Refinements acc = new Refinements();
        RunResult last = null;
        for( int iter=0; iter<MAX_CEGAR_ITERS; iter++ ) {
            RunResult r = runOnePass(src, arg, sysdir, mode, acc, iter, graph);
            r.refs = acc;
            last = r;
            if( r.totality.ok ) {
                System.out.println("CEGAR mode " + mode + ": totality ok after " + (iter+1)
                    + " iteration(s); refinements: " + acc);
                break;
            }
            List<Counterexample> cexs = extractCounterexamples(r);
            r.counterexamples = cexs;
            Refinements fresh = selectRefinements(cexs);
            Refinements edgeFresh = selectEdgeRefinements(r);
            Refinements phiFresh = selectPhiPred(r);
            boolean added = acc.addAll(fresh);
            added |= acc.addAll(edgeFresh);
            added |= acc.addAll(phiFresh);
            System.out.println("CEGAR mode " + mode + " iteration " + (iter+1) + ": totality false, "
                + cexs.size() + " counterexample(s), fresh refinements: " + added + " " + fresh
                + " edge: " + edgeFresh + " phiPred: " + phiFresh);
            if( r.ambiguity!=null ) System.out.println("  " + r.ambiguity.summary());
            if( r.phiJoinSummary!=null ) System.out.println("  " + r.phiJoinSummary);
            if( r.phiPredSummary!=null ) System.out.println("  " + r.phiPredSummary);
            if( !added ) {
                System.out.println("CEGAR mode " + mode + ": no refinement applies to the remaining "
                    + cexs.size() + " failure(s); stopping.");
                break;
            }
        }
        return last;
    }

    /** One pass of one mode on a fresh CodeGen, with refinements.
     *  Like runOne but without the TypeCheck/Eval2 tail (that runs
     *  once, on the final iteration's graph, in runOne). */
    private static RunResult runOnePass(String src, long arg, String sysdir, int mode,
                                        Refinements refs, int iteration, boolean graph) throws Exception {
        CodeGen code;
        if( sysdir!=null ) {
            code = new CodeGen(sysdir, "/tmp/cpa-out", null, "Main", src, 123, true, TypeInteger.BOT);
        } else {
            code = new CodeGen(src);
        }
        code.driver(CodeGen.Phase.Allocation);
        if( !code._allocation._pointsTo.verify() ) System.err.println("WARNING: PointsTo did not verify");
        RunResult r = run(code, mode, refs, graph);
        r.cegarIteration = iteration;
        r.code = code;
        return r;
    }

    // ---- driver ---------------------------------------------------------

    public static void main(String[] args) throws Exception {
        if( args.length < 1 ) {
            System.err.println("usage: CpaFreeInsert <program.smp> [arg] [sysdir] [mode: 1|2|both] [nocegar] [graph] [c]");
            System.exit(2);
        }
        // Flags `graph`, `c` and `nocegar` may appear anywhere after the
        // program name (so `box.smp graph` and `box.smp 42 graph`
        // both work); the remaining arguments keep their old
        // positional meaning, so existing invocations are unchanged.
        List<String> pos = new ArrayList<>();
        boolean graph = false, clisting = false, cegar = true;
        for( int i=1; i<args.length; i++ ) {
            if( args[i].equals("graph") ) graph = true;
            else if( args[i].equals("c") ) clisting = true;
            else if( args[i].equals("nocegar") ) cegar = false;
            else pos.add(args[i]);
        }
        String src = Files.readString(Path.of(args[0]));
        long arg = pos.size() > 0 ? Long.parseLong(pos.get(0)) : 42;
        String sysdir = pos.size() > 1 ? pos.get(1) : null;
        int mode = 0; // both
        if( pos.size() > 2 ) mode = pos.get(2).equals("both") ? 0 : Integer.parseInt(pos.get(2));

        RunResult r1 = null, r2 = null;
        if( mode==0 || mode==MODE_HEAP_FREE ) r1 = runOne(src, arg, sysdir, MODE_HEAP_FREE, cegar, graph, clisting);
        if( mode==0 || mode==MODE_STACK_REGION ) r2 = runOne(src, arg, sysdir, MODE_STACK_REGION, cegar, graph, clisting);
        if( graph ) {
            // Single mode: <program>-before.dot / -after.dot next to
            // the program file. Both modes: -mode1- / -mode2- infix
            // so the second run does not overwrite the first.
            boolean both = r1!=null && r2!=null;
            if( r1!=null ) writeGraphFiles(args[0], r1, both);
            if( r2!=null ) writeGraphFiles(args[0], r2, both);
        }
        if( clisting ) {
            // Same naming as graph: <program>-before.c / -after.c
            // next to the program file, -mode1-/-mode2- infix when
            // both modes run. Printed to stdout too, unless the
            // listing is PARTIAL (TicTacToe-scale), where only the
            // path and counts print.
            boolean both = r1!=null && r2!=null;
            if( r1!=null ) writeCFiles(args[0], r1, both);
            if( r2!=null ) writeCFiles(args[0], r2, both);
        }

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

    /** Driver `graph` flag: write before/after DOT next to the
     *  program file, print counts and the render commands, and
     *  render SVGs too if `dot` is on PATH (never fail the run
     *  if it is not, or if rendering times out). */
    private static void writeGraphFiles(String prog, RunResult r, boolean bothModes) throws Exception {
        if( r.graphBefore==null || r.graphAfter==null ) return;
        Path p = Path.of(prog);
        String name = p.getFileName().toString();
        if( name.endsWith(".smp") ) name = name.substring(0, name.length()-4);
        String infix = bothModes ? "-mode" + r.mode : "";
        Path dir = p.getParent()!=null ? p.getParent() : Path.of(".");
        for( String when : new String[]{"before", "after"} ) {
            CpaGraphDot.Capture c = when.equals("before") ? r.graphBefore : r.graphAfter;
            Path dot = dir.resolve(name + infix + "-" + when + ".dot");
            Path svg = dir.resolve(name + infix + "-" + when + ".svg");
            Files.writeString(dot, c.toDot());
            System.out.println("graph mode " + r.mode + " " + when + ": " + dot
                + " (" + c.shownNodes() + " nodes shown of " + c.totalNodes() + " total, "
                + c.shownEdges() + " edges, " + c.newCount() + " NewNode site(s), "
                + c.freeCount() + " FreeNode(s)"
                + (c.focused() ? ", FOCUSED subgraph -- full graph too large to demo" : "") + ")");
            System.out.println("  render: dot -Tsvg -o " + svg + " " + dot);
            try {
                Process proc = new ProcessBuilder("dot", "-Tsvg", "-o",
                    svg.toString(), dot.toString()).redirectErrorStream(true).start();
                if( proc.waitFor(60, java.util.concurrent.TimeUnit.SECONDS) ) {
                    if( proc.exitValue()==0 ) System.out.println("  rendered: " + svg);
                    else System.out.println("  dot failed (exit " + proc.exitValue()
                        + "); DOT file is still written");
                } else {
                    proc.destroyForcibly();
                    System.out.println("  dot timed out after 60s; DOT file is still written");
                }
            } catch( java.io.IOException e ) {
                System.out.println("  dot not on PATH; render with the command above");
            }
        }
    }

    /** Driver `c` flag: write before/after pseudo-C listings next
     *  to the program file (graph flag's naming), print counts, and
     *  print the listing itself unless it is PARTIAL. */
    private static void writeCFiles(String prog, RunResult r, boolean bothModes) throws Exception {
        if( r.cBefore==null || r.cAfter==null ) return;
        Path p = Path.of(prog);
        String name = p.getFileName().toString();
        if( name.endsWith(".smp") ) name = name.substring(0, name.length()-4);
        String infix = bothModes ? "-mode" + r.mode : "";
        Path dir = p.getParent()!=null ? p.getParent() : Path.of(".");
        for( String when : new String[]{"before", "after"} ) {
            CpaCListing.Capture c = when.equals("before") ? r.cBefore : r.cAfter;
            Path out = dir.resolve(name + infix + "-" + when + ".c");
            Files.writeString(out, c.text);
            System.out.println("c listing mode " + r.mode + " " + when + ": " + out
                + " (" + c.lines + " lines, " + c.functionsShown + " of "
                + c.functionsTotal + " functions, " + c.newCount
                + " NewNode site(s), " + c.freeCount + " FreeNode(s)"
                + (c.partial ? ", PARTIAL -- alloc/free functions only" : "") + ")");
            if( !c.partial ) {
                System.out.println("----- " + out + " -----");
                System.out.print(c.text);
                System.out.println("----- end " + out + " -----");
            }
        }
    }

    /** Public entry for tests (CpaFreeTest): one mode end to end on a
     *  source string -- CEGAR loop, insertion, totality, Eval2, and
     *  the scheduled-order check -- exactly as the driver runs it,
     *  minus graph/C-listing output. sysdir null for no stdlib, else
     *  the sys source directory (e.g. "src/main/smp" from chapter33). */
    public static RunResult runProgram(String src, long arg, String sysdir, int mode) throws Exception {
        return runOne(src, arg, sysdir, mode, true, false, false);
    }

    private static RunResult runOne(String src, long arg, String sysdir, int mode) throws Exception {
        return runOne(src, arg, sysdir, mode, true, false, false);
    }

    private static RunResult runOne(String src, long arg, String sysdir, int mode, boolean cegar, boolean graph, boolean clisting) throws Exception {
        // C listing, before: a FRESH CodeGen driven to LocalSched
        // (GlobalCodeMotion RPO + ListScheduler within-block order
        // is the ground-truth statement order). Scheduling mutates
        // the graph (data-node ctrl slots, cloned constants,
        // unlinking), so it must not run on the graph the analysis
        // is about to read; node ids are stable across fresh parses
        // (the CEGAR loop already relies on that), so labels still
        // cross-reference. On scheduling failure, fall back to a
        // fresh Allocation-phase graph and unscheduled order, and
        // say so in the listing header.
        CpaCListing.Capture cBefore = clisting
            ? captureBeforeListing(src, sysdir, mode) : null;
        // CEGAR loop (default): iterate analysis+insertion+totality on
        // fresh graphs, refining on the failures. The final iteration's
        // graph (kept in r.code) is the one driven to TypeCheck/Eval2
        // below, so the runtime check exercises the refined graph, not
        // the baseline. With nocegar, a single baseline pass runs.
        CodeGen code;
        RunResult r;
        if( cegar ) {
            r = runCegar(src, arg, sysdir, mode, graph);
            code = r.code;
        } else {
            if( sysdir!=null ) {
                code = new CodeGen(sysdir, "/tmp/cpa-out", null, "Main", src, 123, true, TypeInteger.BOT);
            } else {
                code = new CodeGen(src);
            }
            code.driver(CodeGen.Phase.Allocation);
            if( !code._allocation._pointsTo.verify() ) System.err.println("WARNING: PointsTo did not verify");
            r = run(code, mode, new Refinements(), graph);
            r.code = code;
        }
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
            + " | transferred: " + r.transferredSites + " | retained: " + r.retainedSites
            + " | residualized: " + r.residualizedSites
            + " | If-mem walk unblocked: " + r.memWalkUnblocked + " edge mem(s)");
        if( r.ambiguity!=null ) {
            System.out.println(r.ambiguity.summary());
            if( r.phiJoinSummary!=null ) System.out.println(r.phiJoinSummary);
            if( r.phiPredSummary!=null ) System.out.println(r.phiPredSummary);
            int shown = 0;
            for( CpaEdgeAmbiguity.AmbiguousEdge e : r.ambiguity.edges() ) {
                if( shown>=60 ) break;
                System.out.println("  AMBIG " + e);
                shown++;
            }
            if( r.ambiguity.edges().size()>shown )
                System.out.println("  ... and " + (r.ambiguity.edges().size()-shown) + " more ambiguous edges");
            Map<String,Integer> hist = new TreeMap<>();
            for( CpaEdgeAmbiguity.AmbiguousEdge e : r.ambiguity.edges() )
                hist.merge(e.cause() + " :: " + e.datum(), 1, Integer::sum);
            List<Map.Entry<String,Integer>> top = new ArrayList<>(hist.entrySet());
            top.sort((a, b) -> b.getValue() - a.getValue());
            System.out.println("  ambiguous-edge histogram (cause :: datum):");
            for( int i=0; i<Math.min(100, top.size()); i++ )
                System.out.println("    " + top.get(i).getValue() + "x " + top.get(i).getKey());
            if( top.size()>100 ) System.out.println("    ... and " + (top.size()-100) + " more datum classes");
        }
        for( String rs : r.residualSummaries ) System.out.println(rs);
        if( cegar ) System.out.println("CEGAR iterations used: " + (r.cegarIteration+1));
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
        // Scheduled-order check + C listing, after: schedule the
        // transformed graph only now, after totality and Eval2, so
        // scheduling cannot perturb any decision, count, or the
        // Eval2 result. The check (CpaSchedCheck) runs whether or
        // not the listing was requested: a use scheduling after
        // its site's free, on a path through the free, is a
        // use-after-free the graph-level totality checker cannot
        // see. If scheduling the transformed graph throws (GCM
        // has crashed on such graphs before), the check reports
        // itself unavailable and the listing falls back to a fresh
        // CodeGen with insertion re-run under the final
        // refinements, rendered unscheduled.
        Throwable schedFail = null;
        try {
            code.driver(CodeGen.Phase.LocalSched);
            r.schedViolations = CpaSchedCheck.check(code, r.sites, r.useNodes);
        } catch( Throwable t ) {
            schedFail = t;
            r.schedCheckNote = "scheduling transformed graph failed (" + t + ")";
        }
        if( r.schedViolations!=null ) {
            System.out.println("scheduled-order check: " + r.schedViolations.size()
                + " violation(s)");
            int shown = 0;
            for( String v : r.schedViolations ) {
                if( shown++>=20 ) {
                    System.out.println("  ... and " + (r.schedViolations.size()-20) + " more");
                    break;
                }
                System.out.println("  SCHED-FAIL " + v);
            }
        } else {
            System.out.println("scheduled-order check: unavailable -- " + r.schedCheckNote);
        }
        if( clisting ) {
            r.cBefore = cBefore;
            r.cAfter = schedFail==null
                ? CpaCListing.captureScheduled(code,
                    "after free insertion (mode " + mode + ")")
                : captureAfterListing(src, sysdir, mode, r, code, schedFail);
        }
        return r;
    }

    private static CodeGen freshCodeGen(String src, String sysdir) {
        return sysdir!=null
            ? new CodeGen(sysdir, "/tmp/cpa-out", null, "Main", src, 123, true, TypeInteger.BOT)
            : new CodeGen(src);
    }

    private static CpaCListing.Capture captureBeforeListing(String src, String sysdir, int mode) {
        String title = "before free insertion (mode " + mode + ")";
        try {
            CodeGen fresh = freshCodeGen(src, sysdir);
            fresh.driver(CodeGen.Phase.LocalSched);
            return CpaCListing.captureScheduled(fresh, title);
        } catch( Throwable t ) {
            CodeGen fresh = freshCodeGen(src, sysdir);
            fresh.driver(CodeGen.Phase.Allocation);
            return CpaCListing.capture(fresh, title,
                "scheduling failed (" + t + "); FALLBACK unscheduled order");
        }
    }

    /** After-listing fallback when scheduling the transformed
     *  graph threw (the caller already tried, for the
     *  scheduled-order check): re-run insertion on a fresh CodeGen
     *  under the final refinements, rendered unscheduled. */
    private static CpaCListing.Capture captureAfterListing(String src, String sysdir,
                                                           int mode, RunResult r, CodeGen code,
                                                           Throwable schedFail) {
        String title = "after free insertion (mode " + mode + ")";
        try {
            CodeGen fresh = freshCodeGen(src, sysdir);
            fresh.driver(CodeGen.Phase.Allocation);
            run(fresh, mode, r.refs, false);
            return CpaCListing.capture(fresh, title,
                "scheduling transformed graph failed (" + schedFail
                + "); FALLBACK unscheduled order, insertion re-run on fresh graph");
        } catch( Throwable t2 ) {
            return CpaCListing.capture(code, title,
                "scheduling failed (" + schedFail + ") and fallback re-run failed (" + t2
                + "); FALLBACK unscheduled order on transformed graph");
        }
    }
}
