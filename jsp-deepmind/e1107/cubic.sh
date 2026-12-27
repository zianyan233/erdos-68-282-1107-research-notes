#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
cc -std=c11 -O3 -Wall -Wextra -fno-modules cubic.c -o cubic
./cubic "${1:-100000000}"
