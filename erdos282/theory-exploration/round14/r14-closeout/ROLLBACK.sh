#!/bin/sh
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
set -eu
[ "$#" -eq 1 ] && [ -f "$1" ] && [ ! -L "$1" ] || { echo 'Usage: ROLLBACK.sh TARGET_COPY' >&2; exit 2; }
case "$1" in /*) dst=$1;; *) dst=./$1;; esac
src=$(CDPATH= cd -P "$(dirname "$0")" && pwd)/verify_r14_f.py.pristine
[ -r "$src" ] && [ ! "$src" -ef "$dst" ] || exit 3
cp "$src" "$dst"
cmp -s "$src" "$dst"
