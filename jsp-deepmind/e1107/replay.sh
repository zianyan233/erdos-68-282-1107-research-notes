#!/bin/sh
# 不改依赖，按本地 import 拓扑顺序一次只重放一个文件。
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
exec python3 -B replay.py "$@"
