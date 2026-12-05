#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
job=$(realpath -m "/dev/shm/${SLURM_JOB_ID:?Set SLURM_JOB_ID to your private job ID}")
[[ "$job" == /dev/shm/* && "$job" != /dev/shm && $(pwd -P) == "$job"/* && $(stat -f -c %T .) == tmpfs ]] || { echo 'Build inside the private job directory on tmpfs.' >&2; exit 2; }
umask 077
mkdir -p bin tmp
export TMPDIR=$PWD/tmp
compile() {
    local target=$1 opt=-O3
    if [[ $target == ends ]]; then opt=-O2; fi
    /usr/bin/g++ "$opt" -std=c++17 -frounding-math -ffp-contract=off -fno-fast-math -I"$src/$target" -I"$src/common" "$src/$target/$target.cpp" -lgmpxx -lgmp -o "bin/$target.new"
    mv -- "bin/$target.new" "bin/$target"
    if [[ $target == ends ]]; then
        /usr/bin/g++ -O2 -std=c++17 "$src/ends/check-cover.cpp" -o bin/check-cover.new
        mv -- bin/check-cover.new bin/check-cover
    fi
}
case ${1:-all} in
    conversion|tube|ends) compile "$1";;
    all) pids=(); for target in conversion tube ends; do compile "$target" & pids+=("$!"); done; status=0; for pid in "${pids[@]}"; do wait "$pid" || status=1; done; exit "$status";;
    *) exit 2;;
esac
