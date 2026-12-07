import gzip
import hashlib
import os
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

from cases import PACKET, load
from matrix import TARGET, check_record
from spatial import check_spectral_branch, check_spectral_tail


OUTPUT = threading.Lock()


def emit(*lines):
    # Each worker reports through this lock, one complete line at a time.
    with OUTPUT:
        sys.stdout.write(''.join(f'{line}\n' for line in lines))
        sys.stdout.flush()


def verify(case, mode):
    low, high, denominator, cut, exponent = load(case)
    folder = Path('records') / str(case)
    folder.mkdir(exist_ok=True, parents=True)
    sign = 'plus' if mode == 'plus' else 'minus'
    matrix = mode in TARGET
    binary = folder / f'{mode}.bin'
    env = dict(os.environ, PROFILE_JETS='nodal', KEEP_LINEAR='1', INDUCED_SHIFT=sign, RECORD_PATH=str(binary.resolve()))
    args = ['spectral-tables', '0x1p-5', '16', 'direct', '256', '56'] if matrix else ['spectral-' + mode]
    log = folder / f'{mode}.log'
    try:
        with log.open('wb') as out:
            run = subprocess.run(['./spectral', str(low), str(high), str(denominator), *args], env=env, stdout=out,
                                 stderr=subprocess.PIPE)
        notes = run.stderr.decode('ascii', 'replace').split()
        if run.returncode:
            raise ValueError(f'spectral exited with status {run.returncode}: {" ".join(notes)}')
        if matrix:
            grid = 1 << 160
            ref = (low * grid // denominator - (-high * grid // denominator)) // 2
            if check_record(folder, sign, ref)[0] != TARGET[sign]:
                raise ValueError('pivot signature mismatch')
            data = bytearray(gzip.compress(binary.read_bytes(), compresslevel=1, mtime=0))
            data[9] = 3
            binary.with_suffix('.bin.gz').write_bytes(data)
            binary.unlink()
        elif mode == 'branch':
            check_spectral_branch(log.read_text().split(), (low, high, denominator))
        else:
            check_spectral_tail(mode, log.read_text().split(), Fraction(high, denominator), Fraction(cut), exponent)
        lines = []
        for path in ([log, binary.with_suffix('.bin.gz')] if matrix else [log]):
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if expected.get(str(path)) != digest:
                raise ValueError(f'{path}: SHA-256 mismatch')
            lines.append(f'{digest}  {path}')
        if notes:
            lines.append(f'case {case} {mode} note: {" ".join(notes)}')
        emit(*lines, f'case {case} {mode} PASS')
        return True
    except Exception as error:
        emit(f'case {case} {mode} FAIL: {error}')
        return False


if __name__ == '__main__':
    bounds = list(map(int, sys.argv[1:]))
    if len(bounds) > 2:
        sys.exit('Usage: run.sh [FIRST [LAST]]')
    first, last = (1, 317) if not bounds else (bounds[0], bounds[-1])
    if not 1 <= first <= last <= 317:
        sys.exit('Expected an inclusive slice within 1..317')
    manifest = PACKET / 'EXPECTED.sha256'
    pairs = [line.split() for line in manifest.read_text().splitlines()]
    if any(len(pair) != 2 or len(pair[0]) != 64 or not set(pair[0]) <= set('0123456789abcdef') for pair in pairs):
        sys.exit('Malformed line in EXPECTED.sha256')
    expected = {path: digest for digest, path in pairs}
    names = ('minus.log', 'minus.bin.gz', 'plus.log', 'plus.bin.gz', 'branch.log', 'left.log', 'right.log')
    if len(expected) != len(pairs) or set(expected) != {f'records/{case}/{name}' for case in range(1, 318) for name in names}:
        sys.exit('Expected seven SHA-256 entries for each of 317 cases')
    tasks = [(case, mode) for case in range(first, last + 1) for mode in ('minus', 'plus', 'branch', 'left', 'right')]
    workers = min(len(os.sched_getaffinity(0)), int(os.environ.get('SLURM_CPUS_PER_TASK', '1')))
    with ThreadPoolExecutor(workers) as pool:
        passed = sum(pool.map(lambda args: verify(*args), tasks))
    print(f'Record directory: {Path.cwd()}/records')
    print(f'{passed}/{len(tasks)} checks ' + ('PASS' if passed == len(tasks) else 'FAIL'))
    sys.exit(passed != len(tasks))
