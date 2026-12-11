# CPA free-insertion test programs

Programs for the CPA free-insertion pass (`CpaFree` / `CpaFreeInsert`).
Most are verbatim from Chapter33Test; `phiuse.smp` and
`phiuse-oneif.smp` are the crafted Phi-predicate cases.

## Build (from the repo root)

`make` alone fails: the analysis classes (main) import `Eval2` (test).
Compile them together, with `-sourcepath`:

```sh
cd chapter33 && make libs && cd ..   # on NixOS: make SHELL=$(command -v bash) libs
find isa/src/main/java graph/src/main/java print/src/main/java \
     chapter33/src/main/java \
     chapter33/src/test/java/com/seaofnodes/simple/Eval2.java \
     -name "*.java" > /tmp/son-sources.txt
javac -d /tmp/son-try2 -cp chapter33/lib/junit-4.12.jar:chapter33/lib/hamcrest-core-1.3.jar \
  -sourcepath isa/src/main/java:isa/src/test-support/java:graph/src/main/java:print/src/main/java:chapter33/src/main/java:chapter33/src/test/java \
  @/tmp/son-sources.txt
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
```

Driver usage: `CpaFreeInsert <program.smp> [arg] [sysdir] [mode: 1|2|both] [nocegar] [graph] [c]`.
Mode 1 is heap + inserted free; mode 2 is the stack/region refinement.
Expected: box Eval2 42, factory 85, loopcell 41 (mode-1 totality
passes), phiuse-oneif prints the discovered predicate
`use iff (arg==1 AND Phi#183!=null)`, TicTacToe Eval2 1 (~13 s).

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

**Known finding the scheduled listing exposes:** a FreeNode has
no memory dependence to a later load of the freed object, so
the scheduler can sink that load past the free (phiuse L252:
`free(b)` schedules before `t266 = b->n`), and in factory the
free of the first `make_noInline` result schedules before
`read_noInline(first)` reads it through the field. Eval2 frees
are no-ops so results stay correct; native code would be
use-after-free. The graph-level totality checker does not model
scheduling motion.
