#!/bin/sh
set -eu
cd "$(dirname "$0")"
j="$(cd ../.. && pwd)"
root="$HOME/justin-sun-prize-hunter/erdos910-parts-i-lean"
export LEAN_PATH="$j/e1107:$j/pilot:$root/.lake/build/lib/lean"
for lib in "$root"/.lake/packages/*/.lake/build/lib/lean; do
 [ ! -d "$lib" ] || LEAN_PATH="$LEAN_PATH:$lib"
done
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j1 ArtinWindow.lean
