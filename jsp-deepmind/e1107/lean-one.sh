#!/bin/sh
# 仅用既有依赖，只在当前专线下写入。
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
pilot=$(cd ../pilot && pwd)
tool="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
root="$HOME/justin-sun-prize-hunter/erdos910-parts-i-lean"
test -f "$pilot/FormalConjecturesForMathlib/Data/Nat/Full.olean"
test "$(cat "$root/lean-toolchain")" = 'leanprover/lean4:v4.36.0'
LEAN_PATH="$here:$pilot:$root/.lake/build/lib/lean"
for lib in "$root"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
export TMPDIR="$here"
exec "$tool" -j1 "$@"
