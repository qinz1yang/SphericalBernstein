#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
base=/dev/shm/${SLURM_JOB_ID:?set SLURM_JOB_ID to a private job identifier}
work=$(realpath -m "${WORK:-$base/nodal-envelopes}")
[[ $work == "$base/"* ]] || { echo 'FAIL build: WORK must be private to the job in /dev/shm' >&2; exit 1; }
umask 077
mkdir -p "$work/bin" "$work/tmp"
export TMPDIR="$work/tmp"
flags=(-O2 -std=c++17 -frounding-math -ffp-contract=off -fno-fast-math)
compile() {
    local name=$1 source; shift
    source=$1; shift
    /usr/bin/g++ "${flags[@]}" "$@" "$source" -lgmpxx -lgmp -o "$work/bin/$name.new"
    mv "$work/bin/$name.new" "$work/bin/$name"
}
compile nodal "$src/nodal/nodal.cpp" -DDISK_DEGREE=7 -I"$src/nodal" & nodal=$!
compile integral "$src/integral/cover.cpp" -I"$src/integral" -I"$src/charts" & integral=$!
compile derivative "$src/derivative/cover.cpp" -I"$src/derivative" -I"$src/charts" & derivative=$!
status=0; for child in "$nodal" "$integral" "$derivative"; do wait "$child" || status=1; done
exit "$status"
