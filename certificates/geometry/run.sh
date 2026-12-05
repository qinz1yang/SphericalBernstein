#!/usr/bin/env bash
set -euo pipefail
umask 077
src=$(cd -- "$(dirname -- "$0")/src" && pwd -P)
exec python3 -E -s -B "$src/driver.py" "$@"
