#!/usr/bin/env bash
set -euo pipefail
umask 077
pkg=$(cd "$(dirname "$0")" && pwd -P)
[[ ${SLURM_JOB_ID:?} =~ ^[0-9]+$ ]]
base=/dev/shm/$SLURM_JOB_ID
mkdir -p "$base"
[[ $(realpath "$base") == "$base" && -O $base && $(stat -f -c %T "$base") == tmpfs ]]
work=$(mktemp -d "$base/spectral.XXXXXXXX")
cd "$work"
export TMPDIR=$work LC_ALL=C PYTHONDONTWRITEBYTECODE=1
[[ $(sha256sum < "$pkg/../inputs/INPUTS.sha256" | cut -d' ' -f1) == 5d12f5eb0e03f0d1c755a0f761c5341af5b6b02ca97457e6aad0efab78c7ccb0 ]] || { echo 'FAIL input manifest is not the released INPUTS.sha256' >&2; exit 1; }
[[ $(wc -l < "$pkg/../inputs/INPUTS.sha256") == 37 ]] || { echo 'FAIL input manifest must list 37 files' >&2; exit 1; }
(cd "$pkg/../inputs" && sha256sum -c --status INPUTS.sha256)
mkdir -p inputs/results/root-parameter30
ln -s "$pkg/../inputs/spline.model" inputs/d-0.model
ln -s "$pkg/../inputs/folded-base.model" inputs/fine-4.model
ln -s "$pkg/../inputs/seed.model" inputs/refined.model
ln -s "$pkg/../inputs/centers.family" inputs/results/root-parameter30/centers.family
ln -s "$pkg/../inputs/ordinate-00.profile" inputs/results/root-parameter30/d-0.profile
ln -s "$pkg/../inputs/ordinate-07.profile" inputs/results/root-parameter30/d-0x1.070508p-3.profile
ln -s "$pkg/../inputs/ordinate-05.profile" inputs/results/root-parameter30/d-0x1.12614p-4.profile
ln -s "$pkg/../inputs/ordinate-16.profile" inputs/results/root-parameter30/d-0x1.1ac26p-1.profile
ln -s "$pkg/../inputs/ordinate-11.profile" inputs/results/root-parameter30/d-0x1.2fc038p-2.profile
ln -s "$pkg/../inputs/ordinate-17.profile" inputs/results/root-parameter30/d-0x1.3539b4p-1.profile
ln -s "$pkg/../inputs/ordinate-18.profile" inputs/results/root-parameter30/d-0x1.4f1bbcp-1.profile
ln -s "$pkg/../inputs/ordinate-08.profile" inputs/results/root-parameter30/d-0x1.52cf7p-3.profile
ln -s "$pkg/../inputs/ordinate-12.profile" inputs/results/root-parameter30/d-0x1.61c888p-2.profile
ln -s "$pkg/../inputs/ordinate-04.profile" inputs/results/root-parameter30/d-0x1.621e2p-5.profile
ln -s "$pkg/../inputs/ordinate-02.profile" inputs/results/root-parameter30/d-0x1.66078p-7.profile
ln -s "$pkg/../inputs/ordinate-01.profile" inputs/results/root-parameter30/d-0x1.6704p-9.profile
ln -s "$pkg/../inputs/ordinate-19.profile" inputs/results/root-parameter30/d-0x1.681fe4p-1.profile
ln -s "$pkg/../inputs/ordinate-06.profile" inputs/results/root-parameter30/d-0x1.87222p-4.profile
ln -s "$pkg/../inputs/ordinate-20.profile" inputs/results/root-parameter30/d-0x1.8p-1.profile
ln -s "$pkg/../inputs/ordinate-03.profile" inputs/results/root-parameter30/d-0x1.90f2p-6.profile
ln -s "$pkg/../inputs/ordinate-13.profile" inputs/results/root-parameter30/d-0x1.958c98p-2.profile
ln -s "$pkg/../inputs/ordinate-21.profile" inputs/results/root-parameter30/d-0x1.967918p-1.profile
ln -s "$pkg/../inputs/ordinate-09.profile" inputs/results/root-parameter30/d-0x1.a61bap-3.profile
ln -s "$pkg/../inputs/ordinate-22.profile" inputs/results/root-parameter30/d-0x1.ab4c24p-1.profile
ln -s "$pkg/../inputs/ordinate-23.profile" inputs/results/root-parameter30/d-0x1.be3ebep-1.profile
ln -s "$pkg/../inputs/ordinate-14.profile" inputs/results/root-parameter30/d-0x1.ca7b4p-2.profile
ln -s "$pkg/../inputs/ordinate-24.profile" inputs/results/root-parameter30/d-0x1.cf1bbcp-1.profile
ln -s "$pkg/../inputs/ordinate-25.profile" inputs/results/root-parameter30/d-0x1.ddb3d8p-1.profile
ln -s "$pkg/../inputs/ordinate-26.profile" inputs/results/root-parameter30/d-0x1.e9de1ep-1.profile
ln -s "$pkg/../inputs/ordinate-27.profile" inputs/results/root-parameter30/d-0x1.f3787p-1.profile
ln -s "$pkg/../inputs/ordinate-28.profile" inputs/results/root-parameter30/d-0x1.fa67e2p-1.profile
ln -s "$pkg/../inputs/ordinate-29.profile" inputs/results/root-parameter30/d-0x1.fe98fcp-1.profile
ln -s "$pkg/../inputs/ordinate-15.profile" inputs/results/root-parameter30/d-0x1p-1.profile
ln -s "$pkg/../inputs/ordinate-10.profile" inputs/results/root-parameter30/d-0x1p-2.profile
ln -s "$pkg/../inputs/ordinate-30.profile" inputs/results/root-parameter30/d-1.profile
"$pkg/src/build.sh"
python3 -B "$pkg/src/driver.py" "$@"
