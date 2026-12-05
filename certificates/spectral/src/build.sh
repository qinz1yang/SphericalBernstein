#!/usr/bin/env bash
set -euo pipefail
[[ $(pwd -P) == /dev/shm/"${SLURM_JOB_ID:?}"/* && $(stat -f -c %T .) == tmpfs ]]
src=$(cd "$(dirname "$0")" && pwd -P)
export TMPDIR=$PWD
/usr/bin/g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-fast-math "$src/fast.cpp" -lgmpxx -lgmp -o spectral
