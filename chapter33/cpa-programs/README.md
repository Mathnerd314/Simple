# CPA free-insertion test programs

Programs for the CPA free-insertion pass (`CpaFree` / `CpaFreeInsert`).
Most are verbatim from Chapter33Test; `phiuse.smp` and
`phiuse-oneif.smp` are the crafted Phi-predicate cases;
`retention-native.smp`, `retention-unknown.smp` and
`retention-static.smp` are Cliff's AllocationChoicesTest /
AllocationSignaturesTest retention cases, verbatim;
`sharedfree-fresh.smp` and `sharedfree-indirect.smp` are Cliff's
AllocationSignaturesTest shared-free cases, verbatim, and
`sharedfree-partial.smp` is the audit case where per-object
freeing is not placeable (below).
`personarray.smp` is Cliff's evil loop from the Dec 11 club
(random overwrite/copy in a Person array, printed each step),
written for the Dec 18 club: the copies-in-container
residualization case, below.

The JUnit home for these cases is
`chapter33/src/test/java/com/seaofnodes/simple/CpaFreeTest.java`,
following Cliff's AllocationChoicesTest/AllocationSignaturesTest
convention (inline source strings). This folder stays as-is for
running the driver on files with the `graph`/`c` flags; the test
class is the convention-following home, not a replacement.

## Build (from the repo root)

`make` alone fails: the analysis classes (main) import `Eval2` (test),
so they are compiled together with `-sourcepath`. Use the script --
it fetches the junit/hamcrest jars on a fresh clone (with the NixOS
`SHELL` override Cliff's makefiles need), wipes `/tmp/son-try2`, and
rebuilds. Re-run it after every pull: stale classes in `/tmp/son-try2`
silently run old code.

```sh
chapter33/cpa-programs/build.sh
```

## Run

```sh
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/phiuse-oneif.smp 1
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/box.smp 42
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/factory.smp 42
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/loopcell.smp 42
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/tictactoe.smp 0 chapter33/src/main/smp
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/personarray.smp 42 both c
```

Driver usage: `CpaFreeInsert <program.smp> [arg] [sysdir] [mode: 1|2|both] [nocegar] [graph] [c]`.
Mode 1 is heap + inserted free; mode 2 is the stack/region refinement.
Expected: box Eval2 42, factory 85, loopcell 41 (mode-1 totality
passes), phiuse-oneif prints the discovered predicate
`use iff (arg==1 AND Phi#183!=null)`, TicTacToe Eval2 1 (~13 s).
The retention programs decide RETAINED in both modes: no FreeNode,
totality FAIL with a named RETAINED failure -- the Box escapes to a
native/retain call or a non-entry-confined static, so freeing it at
the visible frontier would speculate the other side does not retain
(Cliff's RETAINED/INCOMPLETE verdicts).
The sharedfree programs are the per-object accounting cases:
both Boxes are allocated and co-exist, but context-insensitive
points-to merges both sites into the frontier pointer value, so
one shared free of that merged value reclaims one object and
leaks the other (the pass used to report 2 sites INSERTED with
1 FreeNode and totality PASS).  Insertion now prefers each
site's own allocation pointer when it dominates the frontier:
sharedfree-fresh (arg=3, Eval2 7) and sharedfree-indirect
(arg=3, Eval2 3) insert 2 FreeNodes, totality PASS, both modes.
Where a per-object free is not placeable (sharedfree-partial:
one Box unconditional, the other branch-only, `p` naming
either), the remaining merged free may denote the already-freed
Box, so totality FAILs by name -- SHARED-FREE, mode 1; mode 2
refines both to fixed slots and passes.
Person-array (arg=42, Eval2 7321 both modes; arg=0, 10800;
TypeCheck-clean, scheduled-order 0 violations): mode 1
RESIDUALIZES the copies-in-container counter check into the IR.
Site-level may-use stays true through the loop, so no overwrite
store is ever a frontier edge and the frontier alone cannot free
the persons; instead the pass detects the container pattern and
synthesizes a `copiesInContainer` field on Person (allocation
8 -> 16 bytes), counter=1 on fresh copy-in, counter++ on copy
copy-in (increment-before-decrement, so a self-copy nets zero),
and at every abandonmentTransition -- cell overwrite and the
terminal traversal (final print) -- `--old->copiesInContainer
== 0 ? free(old)`.  Mode 1: 5 FreeNodes in graph (array free
after the final print + 4 guarded frees: 3 store transitions +
1 terminal traversal), both Person sites RESIDUALIZED-TOTAL
(structural verification of the transition discipline, not path
coverage -- the checker cannot see the counter), totality ok.
The guarded frees execute 26 overwrite + 7 survivor = 33 times
at arg=42 by the counter invariant (40 persons, 35 + 5, at
arg=0); Eval2's FreeNode is a no-op with no execution hook, so
the count is not instrumented -- evidence is the invariant, the
listing, and Eval2 sums unchanged across seeds vs mode 2.
Mode 2 unchanged: refines all 3 sites (0 FreeNodes, totality
TRUE) by FRAME_REGION retention to frame exit -- sound, but a
person stomped early is retained to return, not freed at first
non-use.  Detection is deliberately narrow (one function, fresh
array container, one word-field element struct, no element
escape, terminal traversal; see `residualizeContainers` in
CpaFreeInsert.java) and does not fire on TicTacToe (residualized
0, mode-1 baseline 101/43/17/9-retained, Eval2 1, unchanged).
Demo listings: `personarray-mode1-before.c` /
`personarray-mode1-after.c` next to the program, regenerated by
the run command above.  Full writeup in the `personarray.smp`
header; `CpaFreeTest.testPersonArrayResidualized` asserts this
behavior.

## Before/after graph output (`graph` flag)

Add `graph` anywhere after the program name to also write
Graphviz DOT files next to the program file: the Sea-of-Nodes
graph before free insertion and after, for the mode run
(`<program>-before.dot` / `<program>-after.dot`; when both modes
run, `-mode1-` / `-mode2-` is inserted so they do not overwrite
each other). FreeNodes are solid red, bold, labelled
`free new#<site>`; NewNode allocation sites are green, labelled
`new#<site>`. Edge/node colors follow Simple's own visualizer
(`graph/web/render.js`): CTRL edges red solid, MEM blue dashed,
DATA gray dotted. The driver prints the exact render commands
and renders the SVGs itself if `dot` is on PATH:

```sh
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/phiuse-oneif.smp 1 graph
dot -Tsvg -o chapter33/cpa-programs/phiuse-oneif-mode1-before.svg \
            chapter33/cpa-programs/phiuse-oneif-mode1-before.dot
dot -Tsvg -o chapter33/cpa-programs/phiuse-oneif-mode1-after.svg \
            chapter33/cpa-programs/phiuse-oneif-mode1-after.dot
```

Small programs are drawn whole (box: 38 nodes before, 43 after;
phiuse-oneif: 69 before, 84 after, mode 1). Above 800 nodes the
writer emits a focused subgraph instead — NewNode sites +
FreeNodes + their 1-hop neighbours — and says so in the file
header and the driver output (TicTacToe mode 1: 352 of 8,576
nodes before, 933 of 9,086 after). The flag does not change any
decision, count, totality verdict, or Eval2 result.

## Before/after C-style listing (`c` flag)

Add `c` anywhere after the program name to also write pseudo-C
listings next to the program file: `<program>-before.c` /
`<program>-after.c` (`-mode1-`/`-mode2-` infix when both modes
run, mirroring `graph`). The listing is printed to stdout too,
unless it is PARTIAL (below). One C function per FunNode, blocks
labelled `L<nid>` (the block head's node id, cross-referencing
the DOT graph and the driver's frontier edges), honest
`if (cond) goto Lx; else goto Ly;` terminators, Phi joins as
comments, memory phis/joins and `(!=0)` refinement casts omitted
(type facts, not computations), and inserted frees unmissable:

```c
    free(b);  // <== INSERTED free new#336
```

Block and statement order is the scheduler's ground truth, not
an approximation: the before listing drives a fresh CodeGen to
LocalSched (GlobalCodeMotion reverse-post-order blocks,
ListScheduler within-block order), and the after listing
schedules the transformed graph only after totality and Eval2,
so scheduling cannot perturb any decision, count, or Eval2
result. If scheduling a graph throws, the listing header says
so plainly and falls back to unscheduled order (after-listing
fallback re-runs insertion on a fresh graph). Statement kinds
not dressed into C print as Cliff's IRPrinter line, verbatim,
in a comment.

```sh
java -cp /tmp/son-try2 com.seaofnodes.simple.codegen.CpaFreeInsert \
  chapter33/cpa-programs/phiuse.smp 1 c
```

Small programs are complete (phiuse mode 1 after: 67 lines, 3
frees). Above 800 nodes the listing is PARTIAL — only functions
containing a NewNode site or inserted free, labelled with
counts, and not printed to stdout (TicTacToe mode 1 after:
2,497 lines, 51 of 184 functions, 102 frees). The flag does not
change any decision, count, totality verdict, or Eval2 result.

**Scheduled-order check (always on):** after Eval2 the driver
schedules the transformed graph and checks that no recorded use
of a site schedules after that site's free on a path through
the free (`scheduled-order check: N violation(s)`; separate
verdict, not folded into totality, because scheduling mutates
the IR and can only run once, on the final graph). This caught
a real bug the graph-level totality checker cannot see: memory
is sliced by alias, a load consumes a precise slice while the
free consumed a bulk MemPhi, so the load had no anti-dependence
on the free and GlobalCodeMotion sank it into the after-free
block (phiuse L252 `free(b)` before `t266 = b->n`). The pass
now threads each free into the memory chain: its mem input is
a MemJoin aggregating the edge mem with the alias slices of
the uses it follows, making it a writer of those slices.
Factory additionally needed the value frontier to count
memory-mediated uses (store to a static, load back, read), so
both frees now land after both reads. The check is per site,
not per instance, so factory_local reports 1 false positive
(the second read is the other instance); TicTacToe still
reports violations, mostly factory-value fallback frees whose
uses are other instances -- see try2-port-notes.md.

## Tests (CpaFreeTest)

`make` cannot run it yet: `make build` in chapter33 fails compiling
main, because the analysis classes (main) import `Eval2` (test) --
the pre-existing wrinkle above, not the test class (importing the
pass from test is the normal direction). Until the driver `main()`s
move to test sources, the working command is build.sh plus a direct
JUnitCore run (from the repo root):

```sh
chapter33/cpa-programs/build.sh
javac -cp /tmp/son-try2:chapter33/lib/junit-4.12.jar -d /tmp/son-try2 \
  chapter33/src/test/java/com/seaofnodes/simple/CpaFreeTest.java
java -cp /tmp/son-try2:chapter33/lib/junit-4.12.jar:chapter33/lib/hamcrest-core-1.3.jar \
  org.junit.runner.JUnitCore com.seaofnodes.simple.CpaFreeTest
# OK (8 tests)
```

The Makefile's test groups wildcard `*Test.java`, so CpaFreeTest
joins group 7 automatically once `make` can build main.
