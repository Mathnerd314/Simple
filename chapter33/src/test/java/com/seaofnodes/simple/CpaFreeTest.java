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

    @Test public void testPersonArrayResidualized() throws Exception {
        // RESIDUALIZED (was the documented known break): Cliff's evil
        // loop (2026-12-11): 8-cell Person array, 64 steps of random
        // overwrite-with-new vs copy-from-another-cell (deterministic
        // LCG seeded from arg; sys has no rand), printing (id sum)
        // every step and after the loop.  arg=42: 33 persons, 26
        // last-copy overwrites, 7 distinct survivors; arg=0: 40
        // persons, 35 + 5.  The per-site frontier cannot free the
        // persons (site may-use stays true through the loop), so
        // mode 1 residualizes Allan's copies-in-container counter
        // into the IR: copiesInContainer field, counter=1 on fresh
        // copy-in, counter++ on copy copy-in, and at every
        // abandonmentTransition (cell overwrite, terminal traversal)
        // --old->copiesInContainer==0 ? free(old).  4 guarded
        // FreeNodes in the graph (3 store transitions + 1 terminal
        // traversal) plus the array free; the guarded frees execute
        // 26 + 7 = 33 times at arg=42 by the counter invariant
        // (Eval2's FreeNode is a no-op with no execution hook, so
        // the count is verified structurally + by the unchanged
        // Eval2 sums, not instrumented).  Totality verdict is the
        // named RESIDUALIZED-TOTAL (structural verification of the
        // transition discipline), not path coverage.  Mode 2 is
        // unchanged: FRAME_REGION retention, 0 frees.  Full writeup
        // in cpa-programs/personarray.smp header.
        String source = """
            struct Person {
                i64 id;
                new Person = { i64 id -> self.id=id; };
            };
            val run_noInline = { i64 seedArg ->
                val people = new Person?[8];
                i64 !state = seedArg*2862933555777941757 + 3037000493;
                i64 !nextId = 1;
                i64 !sum = 0;
                for( int i=0; i<8; i++ ) {
                    people[i] = new Person(nextId);
                    nextId = nextId+1;
                }
                for( int step=0; step<64; step++ ) {
                    state = state*6364136223846793005 + 1442695040888963407;
                    i64 r = state>>>33;
                    int cell = r & 7;
                    int src = (r>>>3) & 7;
                    if( ((r>>>6) & 1) == 0 ) {
                        people[cell] = new Person(nextId);
                        nextId = nextId+1;
                    } else {
                        people[cell] = people[src];
                    }
                    for( int i=0; i<8; i++ ) {
                        val p = people[i];
                        if( p != null ) sum = sum + p.id;
                    }
                }
                for( int i=0; i<8; i++ ) {
                    val p = people[i];
                    if( p != null ) sum = sum + p.id;
                }
                return sum;
            };
            return run_noInline(arg);
            """;
        RunResult m1 = run(source, 42, CpaFreeInsert.MODE_HEAP_FREE);
        assertClean(m1, "7321", 5);
        assertEquals(2, m1.residualizedSites);
        assertEquals(0, m1.skippedSites);
        assertEquals(1, m1.residualSummaries.size());
        assertTrue(m1.residualSummaries.toString(),
                   m1.residualSummaries.get(0).contains("copiesInContainer"));
        assertTrue(m1.totality.perSite.toString(),
                   m1.totality.perSite.values().stream()
                       .filter(v -> v.startsWith("RESIDUALIZED-TOTAL"))
                       .count() == 2);
        // arg=0: 10800, same residualized shape.
        RunResult m1z = run(source, 0, CpaFreeInsert.MODE_HEAP_FREE);
        assertClean(m1z, "10800", 5);
        assertEquals(2, m1z.residualizedSites);
        // Counter logic must not corrupt the program: mode 1 sums
        // match mode 2 (region retention, no counter) across seeds.
        for( long seed = 1; seed <= 5; seed++ ) {
            RunResult a = run(source, seed, CpaFreeInsert.MODE_HEAP_FREE);
            RunResult b = run(source, seed, CpaFreeInsert.MODE_STACK_REGION);
            assertNull("Eval2 error: " + a.evalError, a.evalError);
            assertEquals("seed " + seed, String.valueOf(b.evalResult),
                         String.valueOf(a.evalResult));
            assertTrue("seed " + seed + " totality: " + a.totality.failures,
                       a.totality.ok);
        }
        // Mode 2: retention to frame exit, totality true, no frees.
        RunResult m2 = run(source, 42, CpaFreeInsert.MODE_STACK_REGION);
        assertClean(m2, "7321", 0);
        assertEquals(3, m2.refinedSites);
        assertEquals(0, m2.residualizedSites);
    }

    @Test public void testSharedFreePerObject() throws Exception {
        // Shared-free accounting (Cliff's AllocationSignaturesTest
        // FreshArgumentsAndReturn / IndirectTargetsCompose, Dec 11
        // club): both Boxes are allocated and co-exist, but
        // context-insensitive points-to merges both sites into the
        // frontier pointer value, and the pass used to dedupe on
        // (value, edge) -- 2 sites INSERTED, 1 FreeNode, the other
        // object leaked at runtime, totality PASS.  Per-object
        // accounting: each site frees its own allocation pointer
        // when it dominates the frontier.  Adapted
        // RecursiveFieldsAndPhi (int -> i64 so it TypeChecks) had
        // the same shape in mode 1; mode 2 refined both Links.
        String box = """
            struct Box {
                i64 x;
                new Box={i64 x -> self.x=x;};
            };
            val read_noInline={Box b -> b.x;};
            """;
        String fresh = box + """
            val pass_noInline={Box b -> b;};
            {
                val a=new Box(arg); val b=new Box(arg+1);
                return read_noInline(pass_noInline(a))+read_noInline(pass_noInline(b));
            }
            """;
        String indirect = box + """
            val first_noInline={Box a,Box b -> a;};
            val second_noInline={Box a,Box b -> b;};
            {
                val target=arg ? first_noInline : second_noInline;
                return read_noInline(target(new Box(arg),new Box(arg+1)));
            }
            """;
        for( int mode : new int[]{CpaFreeInsert.MODE_HEAP_FREE,
                                  CpaFreeInsert.MODE_STACK_REGION} ) {
            assertClean(run(fresh, 3, mode), "7", 2);
            assertClean(run(indirect, 3, mode), "3", 2);
        }
        String recursive = """
            struct Link { Link? !next=null; i64 x; new Link={i64 x -> self.x=x;}; };
            val read_noInline={Link p -> p.next ? p.next.x : p.x;};
            {
                val a=new Link(arg); val b=new Link(arg+1);
                a.next=b; b.next=a;
                Link p=arg ? a : b;
                return read_noInline(p);
            }
            """;
        assertClean(run(recursive, 3, CpaFreeInsert.MODE_HEAP_FREE), "4", 2);
        RunResult rec2 = run(recursive, 3, CpaFreeInsert.MODE_STACK_REGION);
        assertClean(rec2, "4", 0);
        assertEquals(2, rec2.refinedSites);
        // Where per-object freeing is not placeable -- one Box
        // unconditional, the other branch-only, p naming either --
        // the branch Box's merged free may denote the first Box
        // (already own-freed): totality must fail by name
        // (SHARED-FREE), not pass on the shared credit.
        String partial = box + """
            {
                val a=new Box(arg);
                Box? !p=a;
                if(arg>10){ val b=new Box(arg+1); p=b; }
                return read_noInline(p);
            }
            """;
        RunResult p1 = run(partial, 3, CpaFreeInsert.MODE_HEAP_FREE);
        assertNull("Eval2 error: " + p1.evalError, p1.evalError);
        assertEquals("3", String.valueOf(p1.evalResult));
        assertEquals(2, p1.freeCount);
        assertFalse("mode 1 must not pass totality on the merged free",
                    p1.totality.ok);
        assertTrue(p1.totality.failures.toString(),
                   p1.totality.failures.stream()
                       .anyMatch(f -> f.contains("SHARED-FREE")));
        assertClean(run(partial, 3, CpaFreeInsert.MODE_STACK_REGION), "3", 0);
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
