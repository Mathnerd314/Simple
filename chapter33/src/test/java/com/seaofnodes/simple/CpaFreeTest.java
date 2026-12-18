package com.seaofnodes.simple;

import com.seaofnodes.simple.codegen.CpaFreeInsert;
import com.seaofnodes.simple.codegen.CpaFreeInsert.RunResult;
import java.io.OutputStream;
import java.io.PrintStream;
import org.junit.Test;
import static org.junit.Assert.*;

/** CPA free-insertion tests, in the AllocationChoicesTest /
 *  AllocationSignaturesTest convention: inline source strings, driven
 *  through the pass end to end (CEGAR loop, insertion, totality,
 *  Eval2, scheduled-order check) via CpaFreeInsert.runProgram.
 *
 *  The same programs also live as files in chapter33/cpa-programs/,
 *  where Allan runs the driver on them with the graph/c flags; this
 *  class is the convention-following test home, not a replacement.
 *
 *  Mode 1 = heap + inserted free (the main pass). Mode 2 = stack/
 *  region refinement where mode 1's proof authorizes it.
 *
 *  Not covered here: weakstores/ptrarray (pre-existing TypeCheck
 *  failure: the ? guard does not narrow), unknown (Eval2 NPE),
 *  arraydel (.del() syntax removed on ch33_try2), tictactoe (scale;
 *  covered by the driver baselines in cpa-programs/README.md). */
public class CpaFreeTest {

    /** Run one mode, silencing the driver's stdout report; assertion
     *  messages carry the verdicts instead. */
    private static RunResult run(String source, long arg, int mode) throws Exception {
        PrintStream out = System.out;
        try {
            System.setOut(new PrintStream(OutputStream.nullOutputStream()));
            return CpaFreeInsert.runProgram(source, arg, null, mode);
        } finally {
            System.setOut(out);
        }
    }

    private static void assertClean(RunResult r, String eval, int freeCount) {
        assertNull("Eval2 error: " + r.evalError, r.evalError);
        assertEquals(eval, String.valueOf(r.evalResult));
        assertTrue("totality failures: " + r.totality.failures, r.totality.ok);
        assertEquals(freeCount, r.freeCount);
        assertNotNull("scheduled-order check unavailable: " + r.schedCheckNote,
                      r.schedViolations);
        assertTrue("scheduled-order violations: " + r.schedViolations,
                   r.schedViolations.isEmpty());
    }

    @Test public void testBox() throws Exception {
        String source = """
            struct Box { int n; new Box = { int x -> n=x; }; };
            return new Box(((arg<<32)>>32)).n;
            """;
        // FIXED_SLOT: mode 1 inserts the free, mode 2 refines it away.
        assertClean(run(source, 42, CpaFreeInsert.MODE_HEAP_FREE), "42", 1);
        RunResult m2 = run(source, 42, CpaFreeInsert.MODE_STACK_REGION);
        assertClean(m2, "42", 0);
        assertEquals(1, m2.refinedSites);
    }

    @Test public void testFactory() throws Exception {
        // The site is returned from make_noInline and read through the
        // function value read_noInline: HEAP in both modes (no callee
        // summary proving non-retention), one free per call result.
        String source = """
            struct Thing {
                i64 x;
                new Thing = { i64 x -> self.x=x; };
            };
            val read_noInline = { Thing t -> t.x; };
            val make_noInline={i64 x -> new Thing(x);};
            val first=make_noInline(arg);
            val second=make_noInline(arg+1);
            return read_noInline(first)+read_noInline(second);
            """;
        assertClean(run(source, 42, CpaFreeInsert.MODE_HEAP_FREE), "85", 2);
        assertClean(run(source, 42, CpaFreeInsert.MODE_STACK_REGION), "85", 2);
    }

    @Test public void testLoopCell() throws Exception {
        // Loop-carried list: mode 1 frees the OLD instance each
        // iteration plus the most-recent after the loop (2 FreeNodes,
        // totality passes via CEGAR oldFree); mode 2 refines.
        String source = """
            struct Cell { Cell? next; i64 x; new Cell = { Cell? n, i64 x -> next=n; self.x=x;}; };
            val read_noInline = { Cell? c -> c ? c.x : 0;};
            Cell? !head = null;
            for(int i=0;i<arg;i++) head = new Cell(head,i);
            return read_noInline(head);
            """;
        assertClean(run(source, 42, CpaFreeInsert.MODE_HEAP_FREE), "41", 2);
        RunResult m2 = run(source, 42, CpaFreeInsert.MODE_STACK_REGION);
        assertClean(m2, "41", 0);
        assertEquals(1, m2.refinedSites);
    }

    @Test public void testPhiUse() throws Exception {
        // Allan's Phi example: used under if arg==1 and if arg==2,
        // pointer itself a Phi(new, null) at the join. The discovered
        // predicate is the disjunction of the use guards.
        String source = """
            struct Box { int n; new Box = { int x -> n=x; }; };
            Box? !b = new Box(7);
            if (arg==0) b = null;
            int r = 0;
            if (arg==1) r = b ? b.n : 0;
            if (arg==2) r = r + (b ? b.n : 0);
            return r;
            """;
        RunResult r = run(source, 1, CpaFreeInsert.MODE_HEAP_FREE);
        assertClean(r, "7", 3);
        assertNotNull(r.phiPredSummary);
        assertTrue(r.phiPredSummary, r.phiPredSummary.contains("arg==1"));
        assertClean(run(source, 0, CpaFreeInsert.MODE_HEAP_FREE), "0", 3);
        assertClean(run(source, 2, CpaFreeInsert.MODE_HEAP_FREE), "7", 3);
        assertClean(run(source, 42, CpaFreeInsert.MODE_HEAP_FREE), "0", 3);
        assertClean(run(source, 1, CpaFreeInsert.MODE_STACK_REGION), "7", 0);
    }

    @Test public void testRetentionBoundaries() throws Exception {
        // Cliff's retention cases (AllocationChoicesTest.
        // NativeRetentionAndUnresolvedEffects, AllocationSignaturesTest.
        // UnknownAndRecursionAreBoundaries / StaticObjectsAreNotFreshPerCall):
        // the Box escapes to a native/retain call or a static saved
        // field, so freeing it at the visible frontier would speculate
        // that the other side does not retain.  Honest exit instead:
        // RETAINED decision, no FreeNode, totality reports a named
        // RETAINED failure (not a pass).  Eval2 is not asserted: it is
        // null/NPE on these programs pre-existing, untransformed.
        String[] sources = {
            """
            struct Box { i64 x; new Box={i64 x -> self.x=x;}; };
            {Box -> i64} native="C";
            {
                val call_noInline={i64 x -> native(new Box(x));};
                return call_noInline(arg);
            }
            """,
            """
            struct Box {
                i64 x;
                new Box={i64 x -> self.x=x;};
            };
            val read_noInline={Box b -> b.x;};
            {Box -> i64} retain="C";
            val recur_noInline={Box b,i64 n -> n ? recur_noInline(b,n-1) : retain(b);};
            { return recur_noInline(new Box(arg),arg); }
            """,
            """
            struct Box {
                i64 x;
                new Box={i64 x -> self.x=x;};
            };
            val read_noInline={Box b -> b.x;};
            Box? !saved=null;
            val save_noInline={Box b -> saved=b; return b.x;};
            val get_noInline={ -> saved;};
            {
                val b=new Box(arg); save_noInline(b);
                val t=get_noInline(); return t ? read_noInline(t) : 0;
            }
            """,
        };
        for( String source : sources )
            for( int mode : new int[]{CpaFreeInsert.MODE_HEAP_FREE,
                                      CpaFreeInsert.MODE_STACK_REGION} ) {
                RunResult r = run(source, 3, mode);
                assertEquals(0, r.freeCount);
                assertEquals(1, r.retainedSites);
                assertEquals("RETAINED", r.decisions.get(0).kind);
                assertFalse("totality must not pass on a retained site",
                            r.totality.ok);
                assertTrue(r.totality.failures.toString(),
                           r.totality.failures.stream()
                               .anyMatch(f -> f.contains("RETAINED")));
            }
    }

    @Test public void testPhiUseOneIf() throws Exception {
        // Minimal Phi case: use iff (arg==1 AND Phi!=null). The free
        // belongs on the use edge and on both not-use edges.
        String source = """
            struct Box { int n; new Box = { int x -> n=x; }; };
            Box? !b = new Box(7);
            if (arg==0) b = null;
            int r = 0;
            if (arg==1) r = b ? b.n : 0;
            return r;
            """;
        RunResult r = run(source, 1, CpaFreeInsert.MODE_HEAP_FREE);
        assertClean(r, "7", 3);
        assertNotNull(r.phiPredSummary);
        assertTrue(r.phiPredSummary,
                   r.phiPredSummary.contains("use iff (arg==1 AND"));
        assertClean(run(source, 0, CpaFreeInsert.MODE_HEAP_FREE), "0", 3);
        assertClean(run(source, 42, CpaFreeInsert.MODE_HEAP_FREE), "0", 3);
        assertClean(run(source, 1, CpaFreeInsert.MODE_STACK_REGION), "7", 0);
    }
}
