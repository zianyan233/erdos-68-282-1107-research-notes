#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
base=$HOME/justin-sun-prize-hunter/erdos910-parts-i-lean
bin=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin
LEAN_PATH="$here:$here/../pilot:$base/.lake/build/lib/lean"
for d in "$base"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done
export LEAN_PATH
exec "$bin/lean" -j1 "$@"
