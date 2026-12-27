#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to a Lake workspace with Mathlib among its dependencies}"
: "${LEAN:=lean}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for lib in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
m=FormalConjecturesForMathlib/Data/Nat
mkdir -p "$build/$m"
(cd jsp-deepmind/pilot; "$LEAN" -j1 -o "$build/$m/Full.olean" "$m/Full.lean")
"$LEAN" -j1 formal/Criteria.lean
