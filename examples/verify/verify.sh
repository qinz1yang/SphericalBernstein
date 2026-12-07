#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
export LC_ALL=C
exec python3 -B "$(dirname -- "$0")/replay.py" "$@"
