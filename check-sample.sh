#!/bin/sh
set -eu
cd "$(dirname "$0")"
testdir=$(mktemp -d)
trap 'rm -rf "$testdir"' EXIT
run() {
  echo "$1: $2"
  (cd "$1"; python3 -B "$2" > "$testdir/out"; cmp "$3" "$testdir/out")
  cat "$testdir/out"
}
run jsp-deepmind/e68 appell.py appell.log
run jsp-deepmind/e68 shadow.py shadow.log
run jsp-deepmind/e1107/Artin387 check_cosets.py tests.log
run jsp-deepmind/e1107 projective-check.py projective-check.log
(cd erdos282/scripts; python3 -B verify_phase3.py)
