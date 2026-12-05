#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
export LC_ALL=C
exec python3 -B replay.py "$@"
