#!/bin/sh
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
d=$(mktemp -d "$PWD/check.XXXXXXXX")
cleanup(){
  for f in "$d/band" "$d/possible" "$d/compare" "$d/second"; do
    if [ -f "$f" ]; then unlink "$f"; fi
  done
  rmdir "$d"
}
trap cleanup EXIT
${CXX:-c++} -std=c++17 -O3 mask.cpp -o "$d/band"
"$d/band" 400 > "$d/possible"
${CXX:-c++} -std=c++17 -O3 audit_mask.cpp -o "$d/compare"
"$d/compare" > "$d/second"
cmp "$d/possible" "$d/second"
python3 -B audit.py
python3 -B certificate.py < "$d/possible"
