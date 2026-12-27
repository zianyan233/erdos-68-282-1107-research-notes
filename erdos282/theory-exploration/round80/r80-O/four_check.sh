#!/bin/sh
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
set -eu
cd "$(dirname "$0")"
T=$(mktemp -d "$PWD/.audit-four.XXXXXX")
cleanup() {
    for f in fourturn four_audit fourturn.txt four_audit.txt; do
        if [ -f "$T/$f" ]; then unlink "$T/$f"; fi
    done
    rmdir "$T"
}
trap cleanup EXIT
export TMPDIR="$T"
for x in fourturn four_audit; do
    "${CXX:-c++}" -std=c++17 -O3 "$x.cpp" -o "$T/$x"
    "$T/$x" 4000 > "$T/$x.txt"
done
python3 -B switching.py "$T/fourturn.txt" "$T/four_audit.txt"
