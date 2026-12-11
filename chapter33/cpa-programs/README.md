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

Driver usage: `CpaFreeInsert <program.smp> [arg] [sysdir] [mode: 1|2|both] [nocegar]`.
Mode 1 is heap + inserted free; mode 2 is the stack/region refinement.
Expected: box Eval2 42, factory 85, loopcell 41 (mode-1 totality
passes), phiuse-oneif prints the discovered predicate
`use iff (arg==1 AND Phi#183!=null)`, TicTacToe Eval2 1 (~13 s).
