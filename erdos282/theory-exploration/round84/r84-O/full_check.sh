#!/bin/sh
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
d=$(mktemp -d "$PWD/check.XXXXXXXX")
cleanup(){
  for f in "$d/band" "$d/ledger"; do
    if [ -f "$f" ]; then unlink "$f"; fi
  done
  rmdir "$d"
}
trap cleanup EXIT
${CXX:-c++} -std=c++17 -O3 carrier.cpp -o "$d/band"
"$d/band" > "$d/ledger"
cat "$d/ledger"
python3 -B last.py < "$d/ledger"
python3 -B wave.py
