package com.seaofnodes.simple.codegen;

import com.seaofnodes.simple.node.*;
import java.util.*;

/** Edge-CEGAR frontierClassification records: what "ambiguous edge" means in this
 *
 *  Theory role: the split-or-check decision, measured.  A frontier
 *  edge whose abstract state still merges zero-uses-remaining
 *  with uses-remaining is unresolved; this class enumerates those
 *  edges and names why each cannot yet take a static free.
 *  pass, and the measurement of the GUARD class.
 *
 *  <h2>Boundary</h2>
 *  This class refines the PASS's own CFG view -- the {@code _succ} /
 *  frontier-edge view that {@link FreeInsertion} builds over Simple's
 *  graph -- never Simple's CFG representation. A "split edge" here is
 *  a refined placement decision (free a different value, at a
 *  different frontier edge of the same site, or with a different mem
 *  lookup) recorded in {@link FreeInsertion.StateSplits}; no
 *  {@code RegionNode} / {@code CProjNode} is created, moved, or
 *  rewired by the refinement itself. The FreeNode splice that follows
 *  a refinement is the ordinary insertion splice.
 *
 *  <h2>Ambiguity definition (as implemented)</h2>
 *  For a site X and a frontier edge c-&gt;s of X (from
 *  {@code SiteDecision.frontierUnderGuards}), the edge is RESOLVED iff an
 *  INSERTED free exists for that exact edge text in the site's record
 *  (a shared free owned by another site counts: the object is freed
 *  on that edge), or the edge was refined-away by an applied
 *  refinement (a {@code phiJoinSites-refined:} note). Otherwise it is
 *  AMBIGUOUS, with exactly one cause, in precedence order:
 *  <ul>
 *  <li>FIELD_LOAD -- the edge's skip note is "needs field-load
 *      synthesis" (cross-function Return edge; no field of the
 *      returned object holds the site).</li>
 *  <li>NO_MEM_IF -- the edge's skip note is "no mem value found at
 *      edge" and the successor is a CProj of an If. (The If itself
 *      has NO mem input -- {@code IfNode.in(1)} is the boolean
 *      predicate, verified by probe -- so the mem must come from the
 *      predecessor block's end mem; see {@code memAtEndOfBlock}'s
 *      predecessor walk.)</li>
 *  <li>PHI_DISAGREE -- the edge's skip note is "free not placeable
 *      here" and the edge pointer's def block is a Region (a join /
 *      loop head, not a FunNode: a function-entry Region is a
 *      cross-function scope failure, not a disagreement): the value
 *      reaching the edge is a Phi input (or the allocation
 *      controlled by the join) whose def does not dominate the free
 *      block, and the Phi's inputs disagree about which concrete
 *      object is live.</li>
 *  <li>CTRL_SHAPE -- the edge's skip note is "successor ctrl input
 *      is not the edge source".</li>
 *  <li>GUARD -- the guard-frontierClassification measurement below fires for the
 *      edge (and no mechanical cause above applies).</li>
 *  <li>LOOP_CARRIED -- the site is SKIPPED and the statement
 *      fallback's gate refused every use block (a use is reachable
 *      after the last use statement, via a loop backedge); no
 *      edge split resolves this, it needs per-iteration recency.</li>
 *  <li>OTHER -- everything else, including frontier edges never
 *      attempted (function-entry {@code 2->X} edges, which are
 *      flat-CFG artifacts: may-use at Start is true because every
 *      function's uses are reachable from it, but no pointer is in
 *      scope at program entry), and not-placeable edges whose
 *      pointer def is not a Region.</li>
 *  </ul>
 *  Each ambiguous edge carries the distinguishing datum (Phi nid /
 *  If nid + literal / loop nid) and a {@code refinable} flag: true
 *  only when an edge-targeted refinement is known to apply to it
 *  (pure join Phi for PHI_DISAGREE; predecessor-walk mem for
 *  NO_MEM_IF; dominating If for GUARD). LOOP_CARRIED, FIELD_LOAD,
 *  CTRL_SHAPE, and multi-site / untracked-Phi PHI_DISAGREE are
 *  UNREFINABLE by edge splitting, by construction -- they are
 *  counted, not pretended away.
 *  <p>LOOP_CARRIED is also reported at SITE level: a SKIPPED site
 *  whose statement fallback was gate-blocked on at least one use
 *  block has loop-carried uses (a block-end free would only free
 *  the last instance). At EDGE level the cause fires only for an
 *  in-scope edge of such a site with no mechanical cause -- on
 *  TicTacToe every such edge already has one, so the edge count
 *  is 0 while the site count is not; both numbers are reported.
 */
public final class FrontierClassification {

    /** Why a frontier edge has no free. */
    public enum UnresolvedCause {
        PHI_DISAGREE, NO_MEM_IF, GUARD, LOOP_CARRIED, FIELD_LOAD, CTRL_SHAPE, OTHER
    }

    /** One ambiguous (site, frontier edge) pair. */
    public record UnresolvedFrontierEdge(
        int siteNid, String edge, UnresolvedCause cause, String datum, boolean refinable) {
        @Override public String toString() {
            return "new#" + siteNid + " " + edge + " " + cause
                + (datum==null ? "" : " [" + datum + "]")
                + (refinable ? " refinable" : " unrefinable");
        }
    }

    /** One guard-frontierClassification measurement for an edge (task definition
     *  (C)): the edge is guard-ambiguous iff the guarded state at c
     *  contains &gt;=2 satisfiable guards disagreeing on some literal
     *  L AND guarded may-use at s differs across the guard classes
     *  (a use is reachable from s under guards consistent with L but
     *  not under guards consistent with ¬L, or vice versa). */
    public record GuardSplitMeasurement(
        boolean ambiguous, int ifNid, int arm, boolean ifDominatesEdge) {}

    /** Everything one run's detection found. {@code entryArtifacts}
     *  counts the OTHER-caused function-entry {@code 2->X} edges
     *  separately, and {@code outOfScope} the OTHER-caused frontier
     *  edges in functions where the pass never places a free (callee
     *  edges: a use of a parameter, whose free belongs in the caller
     *  after the call returns). Both are flat-CFG artifacts of the
     *  whole-program may-use, not real last-use points, and would
     *  otherwise swamp the OTHER bucket; the ACTIONABLE ambiguous
     *  count excludes them.
     *  <p>{@code loopCarriedSites}: SKIPPED (non-factory) sites whose
     *  statement fallback was gate-blocked on at least one use block
     *  -- loop-carried uses, the site-level LOOP_CARRIED signal (see
     *  the class javadoc: the edge-level count can be 0 while this
     *  is not). */
    public record FrontierClassificationReport(
        List<UnresolvedFrontierEdge> edges, Map<UnresolvedCause,Integer> byUnresolvedCause,
        int resolvedEdges, int firstNonUseEdges, int guardAmbiguous,
        int factorySitesExcluded, int entryArtifacts, int outOfScope,
        int loopCarriedSites) {
        public int unresolvedCount() { return edges.size(); }
        public int actionableUnresolved() { return edges.size() - entryArtifacts - outOfScope; }
        public String summary() {
            StringBuilder sb = new StringBuilder();
            sb.append("edge-ambiguity: ").append(unresolvedCount()).append(" ambiguous / ")
              .append(firstNonUseEdges).append(" frontier edges (")
              .append(resolvedEdges).append(" resolved, ")
              .append(actionableUnresolved()).append(" actionable), guard-ambiguous=")
              .append(guardAmbiguous).append(", factory sites excluded=")
              .append(factorySitesExcluded).append(", entry artifacts=")
              .append(entryArtifacts).append(", out-of-scope=")
              .append(outOfScope).append(", loop-carried sites=")
              .append(loopCarriedSites);
            for( UnresolvedCause c : UnresolvedCause.values() )
                sb.append(" ").append(c).append("=").append(byUnresolvedCause.getOrDefault(c, 0));
            return sb.toString();
        }
    }

    /** Purity of a join Phi for one site, from PointsTo facts. */
    public enum PhiSitePurity {
        /** Points-to is exactly this site, no unknown. */
        PURE,
        /** Points-to mentions several sites, or unknown. Freeing it
         *  is unsafe -- it can denote another site's object. */
        MULTI,
        /** PointsTo tracks neither the Phi nor its inputs (e.g. a
         *  Guard-wrapped value): purity is untestable, so the Phi
         *  is treated as unrefinable. */
        UNTRACKED,
        /** No value-Phi found at the join. */
        NONE
    }

    /** A join Phi candidate for a not-placeable edge pointer. */
    public record PhiInfo(Node phi, CFGNode join, PhiSitePurity purity) {}

    /** Purity of a Phi's points-to for one site. */
    public static PhiSitePurity purityOf(PointsTo.Points phiPts, PointsTo.Site site) {
        if( phiPts==null ) return PhiSitePurity.UNTRACKED;
        if( phiPts._unknown ) return PhiSitePurity.MULTI;
        if( phiPts._sites.size()==1 && phiPts._sites.contains(site) ) return PhiSitePurity.PURE;
        if( phiPts._sites.isEmpty() ) return PhiSitePurity.UNTRACKED;
        return PhiSitePurity.MULTI;
    }

    // ---- GUARD measurement -------------------------------------------
    //
    // G = guardSetsByBlock(X) at c. Two guards disagree on literal L iff
    // one contains L and another (both satisfiable) contains L^1.
    // Guarded may-use at s under class L: some guard g of
    // guardSetsByBlock(X) at s has g ∪ {L} satisfiable (the guard the use
    // is reachable under is consistent with taking arm L). The classes
    // differ iff exactly one side has such a guard. Loop Ifs never
    // contradict (GuardedUsesRemaining.satisfiable ignores them), so a disagreement
    // on a loop If alone can never make the classes differ -- the
    // measurement inherits that soundness rule.

    /** Measure guard-frontierClassification for edge c-&gt;s of site X. {@code
     *  stmt} is the run's GuardedUsesRemaining; {@code ifBlockOf} maps an If nid
     *  to the If node's block head (the caller resolves it from its
     *  node table); {@code dominates} answers whether the first block
     *  dominates the second. The dominance test is only consulted
     *  when the edge is ambiguous. */
    public static GuardSplitMeasurement measureGuardSplit(GuardedUsesRemaining stmt, PointsTo.Site site,
                                                CFGNode c, CFGNode s,
                                                java.util.function.Function<Integer,CFGNode> ifBlockOf,
                                                java.util.function.BiPredicate<CFGNode,CFGNode> dominates) {
        if( stmt==null || c==null || s==null ) return new GuardSplitMeasurement(false, -1, -1, false);
        Map<CFGNode,Set<Set<Integer>>> gs = stmt.guardSetsByBlock(site);
        Set<Set<Integer>> atC = gs.getOrDefault(c, Set.of());
        List<Set<Integer>> satC = new ArrayList<>();
        for( Set<Integer> g : atC ) if( stmt.satisfiable(g) ) satC.add(g);
        if( satC.size() < 2 ) return new GuardSplitMeasurement(false, -1, -1, false);
        Set<Integer> lits = new HashSet<>();
        for( Set<Integer> g : satC ) lits.addAll(g);
        Set<Set<Integer>> atS = gs.getOrDefault(s, Set.of());
        for( int l : lits ) {
            boolean hasL = false, hasNotL = false;
            for( Set<Integer> g : satC ) {
                if( g.contains(l) ) hasL = true;
                if( g.contains(l ^ 1) ) hasNotL = true;
            }
            if( !hasL || !hasNotL ) continue;
            boolean mayL = mayUnder(stmt, atS, l);
            boolean mayNotL = mayUnder(stmt, atS, l ^ 1);
            if( mayL != mayNotL ) {
                int ifNid = l >> 1;
                boolean dom = false;
                if( ifBlockOf!=null && dominates!=null ) {
                    CFGNode ifB = ifBlockOf.apply(ifNid);
                    if( ifB!=null ) dom = dominates.test(ifB, headOf(c));
                }
                return new GuardSplitMeasurement(true, ifNid, l & 1, dom);
            }
        }
        return new GuardSplitMeasurement(false, -1, -1, false);
    }

    private static CFGNode headOf(CFGNode c) {
        while( c!=null && !c.blockHead() ) {
            CFGNode p = c.nIns()>0 ? c.cfg(0) : null;
            if( p==null || p==c ) break;
            c = p;
        }
        return c;
    }

    private static boolean mayUnder(GuardedUsesRemaining stmt, Set<Set<Integer>> atS, int lit) {
        for( Set<Integer> g : atS ) {
            Set<Integer> g2 = new HashSet<>(g);
            g2.add(lit);
            if( stmt.satisfiable(g2) ) return true;
        }
        return false;
    }
}
