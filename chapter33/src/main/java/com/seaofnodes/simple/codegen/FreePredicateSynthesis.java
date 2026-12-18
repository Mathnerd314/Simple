package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.node.*;
import com.seaofnodes.simple.type.TypeInteger;
import com.seaofnodes.simple.type.TypeMemPtr;
import java.util.*;

/** Phi predicate discovery for CEGAR (Allan's example, Dec 10, 2026).
 *
 *  Theory role: predicate synthesis for splitting the zero state.
 *  The synthesized predicate P characterizes exactly the concrete
 *  states where uses-remaining is zero, so {@code if (P) free(p)}
 *  is sound; P over locals is discharged statically, P over heap
 *  multiplicity would residualize as a copies-in-container counter.
 *
 *  The case: an allocation's value flows into a Phi at a join, and is
 *  used on one side under guard X and on the other under guard Y.
 *  At the join the may-use is ambiguous -- the analysis cannot tell
 *  whether the join is the last use -- so the predicate is
 *  "it uses iff X or Y". CEGAR discovers that predicate, prints it,
 *  and splits the CFG into use blocks (free after the last use there)
 *  vs not-use blocks (free at the split point).
 *
 *  What is discovered, exactly: the predicate is the DNF of the guard
 *  conjunctions under which a use of the site is reachable by leaving
 *  the Phi's join Region, taken from {@link GuardedUsesRemaining#guardSetsByBlock} --
 *  the same guarded may-use the frontier is built from. Each conjunction
 *  is a set of branch literals {@code (If nid << 1) | arm}; a
 *  conjunction is a path from the join to a use, and the disjunction
 *  over them is the use condition. Literals are post-join only: the
 *  backward propagation from the use blocks never crosses the join
 *  into pre-join guards. The join's own guard sets are NOT used: they
 *  include uses at/before the join (the constructor's initializing
 *  stores, the Phi's own materialization), which seed the empty guard
 *  there and would make the predicate trivially true.
 *
 *  The split is a classification of frontier edges, not a rewrite of
 *  Simple's CFG (the pass's own CFG view cannot be split directly --
 *  see the note in {@link FreeInsertion#memAtEdge}): an edge c-&gt;s
 *  reachable from the join is a ZERO_USES_REMAIN edge iff no disjunct of the
 *  predicate is satisfiable together with the path guard accumulated
 *  from the join to that edge (forward fixpoint, {@link #pathGuards}).
 *  On a ZERO_USES_REMAIN edge the free goes at the split point -- the edge
 *  itself -- with its mem supplied by the downstream-consumer lookup
 *  (memAtEdge case 5); on a USE edge the existing placement (free
 *  after the last use downstream) applies. The totality checker is
 *  the backstop in both cases.
 *
 *  Scope: branch-outcome predicates only. If the use condition needs
 *  data values or ranges (e.g. {@code arg < 3} as a numeric range
 *  rather than a branch outcome), discovery reports the branch
 *  disjunction it found and the data-value cases are the next step,
 *  not done here. */
public final class FreePredicateSynthesis {

    /** One discovered predicate: the use condition for a site's Phi
     *  at its join Region, as a DNF over branch literals. */
    public record FreePredicate(Node phi, CFGNode join, List<Set<Integer>> disjuncts) {
        /** Human-readable form, e.g.
         *  {@code use iff (arg==1 AND Phi#183!=null) OR (arg==2 AND Phi#183!=null)}.
         *  The byNid map resolves If nids to their guard text; without
         *  it ({@link #format()}) literals print as {@code If#<nid> arm <arm>}. */
        public String format() { return format(null); }
        public String format(Map<Integer,Node> byNid) { return format(byNid, Integer.MAX_VALUE); }
        /** Same, showing at most maxDisjuncts disjuncts (long DNFs on
         *  big programs flood the run output). */
        public String format(Map<Integer,Node> byNid, int maxDisjuncts) {
            StringBuilder sb = new StringBuilder("use iff ");
            int n = Math.min(disjuncts.size(), maxDisjuncts);
            for( int i=0; i<n; i++ ) {
                if( i>0 ) sb.append(" OR ");
                Set<Integer> d = disjuncts.get(i);
                if( d.isEmpty() ) { sb.append("true"); continue; }
                sb.append("(");
                int j = 0;
                for( int l : d ) {
                    if( j++>0 ) sb.append(" AND ");
                    sb.append(renderLit(l, byNid));
                }
                sb.append(")");
            }
            if( disjuncts.size() > n ) sb.append(" OR ... (").append(disjuncts.size()-n).append(" more disjuncts)");
            return sb.toString();
        }
        private static String renderLit(int l, Map<Integer,Node> byNid) {
            int ifNid = l >> 1, arm = l & 1;
            Node n = byNid==null ? null : byNid.get(ifNid);
            if( !(n instanceof IfNode iff) ) return "If#" + ifNid + " arm " + arm;
            String g = guardText(iff);
            if( g.equals("If#" + ifNid) ) return g + " arm " + arm;
            // CProj idx 0 is the True arm, idx 1 the False arm
            // (ControlFlow.conditional). Arm 0 renders the guard
            // as-is; arm 1 negates it.
            if( arm==0 ) return g;
            Node pred = iff.in(1);
            if( pred instanceof BoolNode b ) {
                String neg = negateOp(b.op());
                if( neg!=null ) {
                    String a = simpleOperand(pred.in(1)), bb = simpleOperand(pred.in(2));
                    if( a!=null && bb!=null ) return a + neg + bb;
                }
            }
            if( pred!=null && pred._type instanceof TypeMemPtr && g.endsWith("!=null") )
                return g.substring(0, g.length()-"!=null".length()) + "==null";
            return "!(" + g + ")";
        }
        private static String negateOp(String op) {
            return switch( op ) {
            case "==" -> "!="; case "!=" -> "==";
            case "<"  -> ">="; case "<=" -> ">";
            case ">"  -> "<="; case ">=" -> "<";
            default -> null;
            };
        }
        /** Best-effort rendering of one If's guard as source text
         *  (e.g. {@code arg==1} or {@code Phi#183!=null}), else
         *  {@code If#<nid>}. */
        public static String guardText(IfNode iff) {
            Node pred = iff.in(1);
            if( pred instanceof BoolNode b ) {
                String op = b.op();
                Node a = pred.in(1), bb = pred.in(2);
                String sa = simpleOperand(a), sb2 = simpleOperand(bb);
                if( sa!=null && sb2!=null ) return sa + op + sb2;
            }
            // A pointer predicate is a null test: `b? ...` compiles
            // to an If on the pointer itself, not a comparison.
            if( pred!=null && pred._type instanceof TypeMemPtr ) {
                String name = simpleOperand(pred);
                if( name==null ) name = pred instanceof PhiNode ? "Phi#" + pred._nid : pred.label();
                return name + "!=null";
            }
            return "If#" + iff._nid;
        }
        private static String simpleOperand(Node n) {
            // A Parm/Proj (e.g. "arg") or a constant (e.g. "1").
            if( n instanceof ConstantNode c && c._con instanceof TypeInteger ti && ti._min==ti._max ) return Long.toString(ti._min);
            if( n instanceof ParmNode p ) return p.label();
            if( n instanceof ProjNode pj && pj.in(0) instanceof ParmNode p ) return p.label();
            return null;
        }
    }

    /** Discover the use predicate for a site's Phi at its join
     *  Region. The predicate is the DNF of the guard conjunctions
     *  under which a use of the site is reachable by LEAVING the
     *  join: each successor's guard sets from
     *  {@link GuardedUsesRemaining#guardSetsByBlock}, extended by the join-&gt;successor
     *  edge literal. It is deliberately NOT the guard sets at the
     *  join itself: those include uses at/before the join (the
     *  constructor's initializing stores, the Phi's own
     *  materialization), which seed the empty guard there and would
     *  make the predicate trivially true. A use at the join is
     *  already behind any free placed on a downstream edge, so it
     *  says nothing about the split. Returns null when there is
     *  nothing to synthesizeFreePredicate: no use reachable downstream of the join
     *  (empty DNF), or the use is unconditional downstream (the DNF
     *  contains the empty conjunction -- the use happens on every
     *  path out of the join, so there is no split to make). */
    public static FreePredicate synthesizeFreePredicate(GuardedUsesRemaining stmt, PointsTo.Site site, Node phi, CFGNode join,
                                        Map<CFGNode,List<CFGNode>> succ) {
        if( stmt==null || site==null || phi==null || join==null || succ==null ) return null;
        List<Set<Integer>> ds = new ArrayList<>();
        for( CFGNode s : succ.getOrDefault(join, List.of()) ) {
            int l = edgeLit(join, s);
            for( Set<Integer> g : stmt.guardSetsByBlock(site).getOrDefault(s, Set.of()) ) {
                Set<Integer> d = new HashSet<>(g);
                if( l >= 0 ) d.add(l);
                if( d.isEmpty() ) return null; // unconditional use downstream: no split
                if( stmt.satisfiable(d) ) ds.add(new TreeSet<>(d));
            }
        }
        if( ds.isEmpty() ) return null;
        // Prune subsumed conjunctions: keep only minimal ones (a
        // conjunction that is a superset of another adds nothing).
        ds.sort(Comparator.comparingInt(Set::size));
        List<Set<Integer>> kept = new ArrayList<>();
        for( Set<Integer> d : ds ) {
            boolean subsumed = false;
            for( Set<Integer> k : kept ) if( d.containsAll(k) ) { subsumed = true; break; }
            if( !subsumed ) kept.add(d);
        }
        return new FreePredicate(phi, join, kept);
    }

    // ---- forward path guards (from the join) -----------------------

    /** Branch literal of edge c-&gt;s, or -1 when the edge carries none
     *  (only If -&gt; CProj edges carry a literal). Mirrors
     *  {@link GuardedUsesRemaining#edgeLit}, which is private. */
    static int edgeLit(CFGNode c, CFGNode s) {
        if( s instanceof CProjNode p && p.in(0) instanceof IfNode iff )
            return GuardedUsesRemaining.lit(iff._nid, p._idx);
        return -1;
    }

    /** Insert a guard into a guard-set with subsumption + cap.
     *  Mirrors {@link GuardedUsesRemaining#addGuard} (private there): a guard that
     *  is a superset of an existing guard adds nothing; existing
     *  supersets are dropped; on overflow the set widens to top. */
    private static boolean addGuard(Set<Set<Integer>> set, Set<Integer> g0) {
        final Set<Integer> g = g0.size() > GuardedUsesRemaining.MAX_GUARD_LITS ? Set.of() : g0;
        for( Set<Integer> e : set )
            if( e.size() <= g.size() && g.containsAll(e) ) return false;
        set.removeIf(e -> e.size() >= g.size() && e.containsAll(g));
        set.add(g);
        if( set.size() > GuardedUsesRemaining.MAX_GUARDS ) {
            List<Set<Integer>> sorted = new ArrayList<>(set);
            sorted.sort(Comparator.comparingInt(Set::size));
            set.clear();
            set.addAll(sorted.subList(0, GuardedUsesRemaining.MAX_GUARDS));
            for( Set<Integer> e : set )
                if( e.isEmpty() ) { set.clear(); set.add(Set.of()); break; }
        }
        return true;
    }

    /** Forward fixpoint: for every block reachable from the join,
     *  the guard-sets under which it is reached from the join
     *  (conjunctions of branch literals on paths join -&gt; block).
     *  Seeded with the empty guard at the join; bounded like the
     *  backward fixpoint (widen to top on overflow). Blocks not
     *  reachable from the join are absent -- which is itself the
     *  answer for entry artifacts and other-function edges. */
    public static Map<CFGNode,Set<Set<Integer>>> pathGuards(CFGNode join, Map<CFGNode,List<CFGNode>> succ) {
        Map<CFGNode,Set<Set<Integer>>> st = new IdentityHashMap<>();
        if( join==null ) return st;
        st.put(join, new HashSet<>(Set.of(Set.of())));
        Deque<CFGNode> work = new ArrayDeque<>(List.of(join));
        int steps = 0;
        while( !work.isEmpty() ) {
            CFGNode c = work.pop();
            if( ++steps > GuardedUsesRemaining.MAX_WORKLIST_STEPS ) break; // widen lost; callers treat missing as unknown
            for( CFGNode s : succ.getOrDefault(c, List.of()) ) {
                int l = edgeLit(c, s);
                Set<Set<Integer>> tgt = st.computeIfAbsent(s, k -> new HashSet<>());
                boolean changed = false;
                for( Set<Integer> g : new ArrayList<>(st.get(c)) ) {
                    Set<Integer> g2;
                    if( l < 0 ) g2 = g;
                    else { g2 = new HashSet<>(g); g2.add(l); }
                    if( addGuard(tgt, g2) ) changed = true;
                }
                if( changed ) work.add(s);
            }
        }
        return st;
    }

    /** Path guards for traversing edge c-&gt;s from the join: the
     *  guards at c, extended by the edge's own literal. */
    public static Set<Set<Integer>> edgeGuards(Map<CFGNode,Set<Set<Integer>>> pathGuards, CFGNode c, CFGNode s) {
        Set<Set<Integer>> atC = pathGuards.get(c);
        if( atC==null ) return Set.of();
        int l = edgeLit(c, s);
        if( l < 0 ) return atC;
        Set<Set<Integer>> out = new HashSet<>();
        for( Set<Integer> g : atC ) {
            Set<Integer> g2 = new HashSet<>(g);
            g2.add(l);
            out.add(g2);
        }
        return out;
    }

    /** Split classification of one edge under the predicate.
     *  ZERO_USES_REMAIN: no disjunct of the predicate is satisfiable together
     *  with any path guard of the edge -- no use can be reached via
     *  this edge, so the free goes at the split point (the edge).
     *  USE: some disjunct is consistent with the edge's path guard --
     *  a use may happen downstream, so the free goes after the last
     *  use there (existing placement). UNKNOWN: the edge is not
     *  reachable from the join in the forward fixpoint (entry
     *  artifact, other-function edge) -- the predicate says nothing
     *  about it. */
    public enum FrontierEdgeClass { USE, ZERO_USES_REMAIN, UNKNOWN }

    public static FrontierEdgeClass classifyFrontierEdge(GuardedUsesRemaining stmt, FreePredicate pred, Set<Set<Integer>> edgeGuards) {
        if( edgeGuards.isEmpty() ) return FrontierEdgeClass.UNKNOWN;
        for( Set<Integer> eg : edgeGuards )
            for( Set<Integer> d : pred.disjuncts() ) {
                Set<Integer> both = new HashSet<>(eg);
                both.addAll(d);
                if( stmt.satisfiable(both) ) return FrontierEdgeClass.USE;
            }
        return FrontierEdgeClass.ZERO_USES_REMAIN;
    }
}
