#!/bin/sh
# Build the CPA free-insertion driver into /tmp/son-try2.
# Run from anywhere; paths are resolved relative to the repo root.
# Re-run after every pull -- stale classes in /tmp/son-try2 silently
# run old code (unknown flags are swallowed as the sysdir argument).
set -e
cd "$(dirname "$0")/../.."

# Fetch junit/hamcrest on a fresh clone. Cliff's makefiles hardcode
# SHELL := /bin/bash, which does not exist on NixOS, so override it.
if [ ! -f chapter33/lib/junit-4.12.jar ] || [ ! -f chapter33/lib/hamcrest-core-1.3.jar ]; then
  (cd chapter33 && make SHELL="$(command -v bash)" libs)
fi

find isa/src/main/java graph/src/main/java print/src/main/java \
     chapter33/src/main/java \
     chapter33/src/test/java/com/seaofnodes/simple/Eval2.java \
     -name "*.java" > /tmp/son-sources.txt
rm -rf /tmp/son-try2
javac -d /tmp/son-try2 \
  -cp chapter33/lib/junit-4.12.jar:chapter33/lib/hamcrest-core-1.3.jar \
  -sourcepath isa/src/main/java:isa/src/test-support/java:graph/src/main/java:print/src/main/java:chapter33/src/main/java:chapter33/src/test/java \
  @/tmp/son-sources.txt
echo "built: /tmp/son-try2 ($(git log --oneline -1))"
