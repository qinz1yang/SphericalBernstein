#!/usr/bin/env bash
set -euo pipefail
pkg=$(cd "$(dirname "$0")" && pwd -P)
umask 077
base=/dev/shm/${SLURM_JOB_ID:?set SLURM_JOB_ID to a private job identifier}
export WORK=$(realpath -m "${WORK:-$base/nodal-envelopes}")
[[ $WORK == "$base/"* ]] || { echo 'FAIL WORK must be in the job directory in /dev/shm' >&2; exit 1; }
mkdir -p "$WORK/tmp"
cd "$WORK"
export TMPDIR=$WORK/tmp
export LC_ALL=C
unset PYTHONOPTIMIZE LD_PRELOAD SPLINE_PATH INDUCED_SHIFT
exec flock --exclusive "$WORK/run.lock" python3 -IB "$pkg/src/entry.py" "$@"
