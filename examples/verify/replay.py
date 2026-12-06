import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import shutil
from tempfile import TemporaryDirectory
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SPHERES = ('9', '11')
# Per sphere S^N: axial dimension k (N = k + 5), data files, center spline, trace target per span,
# chamber section constant, base potential cap, largest potential increment of the table (numerator
# over 2^20 and an integer bound), and the physical gates of the forcing stage.
CERTIFICATES = {
    '9': dict(axial=4, data=('fine-4.model', 'refined.model', 'packed-423.model', 'graph.table'),
              model='data/packed-423.model', target=2500000000, section=14, cap=4096,
              increment=(310615361, 297), volume=(16 * 22**4, 7**4), norm=(10**24, 16), area=60,
              gates='sup|H| <= 1/2500000000 and ||H||_2 < 4/10^12'),
    '11': dict(axial=6, data=('fine-6.model', 'refined.model', 'center-6.model', 'graph.table'),
               model='data/center-6.model', target=10**8, section=16, cap=1024,
               increment=(337362447, 322), volume=(8 * 22**5, 7**5), norm=(10**24, 9), area=42,
               gates='sup|H| <= 1/100000000 and ||H||_2 < 3/10^12 and |M| <= 42'),
}
SPHERE = '9'
TABLE = 'data/graph.table'
GMP_PREFIXES = ('/opt/homebrew', '/usr/local', '/opt/local')
DEN = 1 << 384
STAGES = ('base', 'center', 'forcing', 'containment', 'index')
PROGRAMS = {
    'base': ('chamber', 'pairs'),
    'center': ('center', 'cover'),
    'forcing': ('certificate', 'disk_check'),
    'containment': ('graph_table',),
    'index': ('lower', 'trial'),
}
GRIDS = {'base': (64, 1), 'center': (32, 8), 'forcing': (256, 192),
         'containment': (256, 64)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(token, low=-(10**18 - 1), high=10**18 - 1):
    """The reader of src/decimal.hpp: an ASCII word [-]digits, leading zeros ignored, at most 18 significant digits."""
    match = re.fullmatch(rb'(-?)0*([0-9]+)' if isinstance(token, bytes) else r'(-?)0*([0-9]+)', token)
    require(match is not None and len(match[2]) <= 18, f'Expected a decimal integer, got {token!r}')
    value = -int(match[2]) if match[1] else int(match[2])
    require(low <= value <= high, f'Integer out of range: {token!r}')
    return value


def graph_table(path):
    """The rows of a graph table under the grammar of src/graph_table.hpp: 256*64 lines separated by LF (a
    final LF is optional), each with eighteen integers separated by ASCII whitespace, the row and column
    first, then eight pairs low <= high within [-2^50, 2^50]."""
    rows = Path(path).read_bytes().split(b'\n')
    if rows[-1] == b'':
        rows.pop()
    require(len(rows) == 256 * 64, 'Graph table size')
    table = []
    for index, line in enumerate(rows):
        fields = line.split()
        require(len(fields) == 18, f'Invalid graph table row {index}')
        values = [integer(field) for field in fields]
        require((values[0], values[1]) == divmod(index, 64)
                and all(-(1 << 50) <= low <= high <= 1 << 50 for low, high in zip(values[2::2], values[3::2])),
                f'Invalid graph table row {index}')
        table.append(values)
    return table


def checked_digests(folder, listing, allowed):
    declared = set()
    for line in (folder / listing).read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = Path(name)
        require(not path.is_absolute() and name not in declared and
                ('..' not in path.parts or name in allowed), f'Invalid path {name} in {listing}')
        require(hashlib.sha256((folder / path).read_bytes()).hexdigest() == digest,
                f'Changed input {name}')
        declared.add(name)
    return declared


def files(folder):
    return {path.relative_to(folder).as_posix() for path in folder.rglob('*')
            if path.is_file() and not any(part.startswith('.') for part in path.relative_to(folder).parts)}


def data_folder():
    return ROOT / 'data' / f'S{SPHERE}'


def certificate():
    return CERTIFICATES[SPHERE]


def verify_manifest():
    sums = tuple(f'../data/S{sphere}/SHA256SUMS' for sphere in SPHERES)
    declared = checked_digests(HERE, 'MANIFEST.sha256', sums)
    actual = {f'{folder}/{name}' for folder in ('src', 'reference') for name in files(HERE / folder)}
    actual.update(('verify.sh', 'replay.py', *sums))
    require(declared == actual, 'Manifest coverage mismatch')
    data = data_folder()
    listed = checked_digests(data, 'SHA256SUMS', ())
    require(listed == files(data) - {'SHA256SUMS'} and listed >= set(certificate()['data']),
            'Data checksum coverage mismatch')


def environment(**extra):
    return dict({'PATH': os.environ.get('PATH', os.defpath), 'LC_ALL': 'C'}, **extra)


def compiler_flags(cxx, gmp):
    macros = subprocess.run([cxx, '-x', 'c++', '-std=c++17', '-E', '-dM', '-'], input='',
                            stdout=subprocess.PIPE, text=True, env=environment(),
                            check=True).stdout.split('\n')
    defined = {line.split()[1] for line in macros if line.startswith('#define ')}
    if '__clang__' in defined:
        flags = ['-ffp-model=strict', '-ffp-contract=off', '-fno-fast-math']
    else:
        require('__GNUC__' in defined, f'{cxx} is neither Clang nor GCC')
        flags = ['-frounding-math', '-fsignaling-nans', '-ffp-contract=off', '-fno-fast-math']
    if defined & {'__x86_64__', '__i386__'}:
        flags += ['-msse2', '-mfpmath=sse']
    prefixes = [gmp] if gmp else [None, *GMP_PREFIXES]
    for prefix in prefixes:
        if prefix is not None and not Path(prefix, 'include', 'gmpxx.h').is_file():
            continue
        extra = [] if prefix is None else ['-isystem', f'{prefix}/include', f'-L{prefix}/lib',
                                           f'-Wl,-rpath,{prefix}/lib']
        with TemporaryDirectory() as probe:
            source = Path(probe, 'probe.cpp')
            source.write_text('#include <gmpxx.h>\nint main() {mpz_class value(1); return value != 1;}\n')
            env = environment(TMPDIR=probe)
            result = subprocess.run([cxx, '-std=c++17', *extra, str(source), '-lgmpxx', '-lgmp',
                                     '-o', str(Path(probe, 'probe'))], env=env,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if result.returncode == 0 and subprocess.run([str(Path(probe, 'probe'))],
                                                         env=env).returncode == 0:
                return flags, extra
    raise ValueError('GMP C and C++ headers and libraries not found; use --gmp PREFIX')


class Replay:
    def __init__(self, work, pool, cxx, flags, gmp):
        self.work = Path(work).resolve()
        self.pool = pool
        self.cxx = cxx
        self.flags = flags
        self.gmp = gmp
        self.run_dir = self.work / 'run'
        (self.run_dir / 'data').mkdir(parents=True)
        for name in certificate()['data']:
            shutil.copyfile(data_folder() / name, self.run_dir / 'data' / name)
        self.env = environment(TMPDIR=str(self.work), SPLINE_PATH=certificate()['model'],
                               MASS_TOL='1/5000000000000')

    def compile(self, name):
        optimization = '-O2' if name in ('chamber', 'pairs', 'cover') else '-O3'
        flags = ['-std=c++17', optimization, *self.flags, f"-DAXIAL={certificate()['axial']}"]
        if name in ('chamber', 'pairs', 'center', 'graph_table', 'lower', 'trial'):
            flags += ['-include', 'src/finite.hpp']
        if name in ('center', 'graph_table'):
            flags += ['-DTENSOR_DEGREE=13']
        if name in ('graph_table', 'lower', 'trial'):
            flags += ['-DGRAPH_BOUNDS']
        subprocess.run([self.cxx, *flags, *self.gmp, f'src/{name}.cpp', '-lgmpxx', '-lgmp',
                        '-o', str(self.work / name)], env=self.env, check=True)

    def run(self, name, *arguments, shift=0):
        result = subprocess.run([str(self.work / name), *map(str, arguments)], cwd=self.run_dir,
                                env=dict(self.env, CARTAN_MASS_SHIFT=str(shift)),
                                stdout=subprocess.PIPE, text=True, check=True)
        return result.stdout.splitlines()

    def shards(self, commands):
        return self.pool.map(lambda command: self.run(*command), commands)

    def reference(self, name, lines, start=0, stop=None):
        expected = Path(f'reference/S{SPHERE}/{name}.cert').read_text().splitlines()[start:stop]
        require(lines == expected, f'{name} replay differs from the reference endpoints')

    def base(self, cell, smoke):
        for program in PROGRAMS['base']:
            print(*self.run(program, 'calibrate'), sep='\n')
        rows = range(64) if cell is None else (cell[0],)
        chamber = [line for lines in self.shards(
            ('chamber', certificate()['section'], 7, 48, row, row + 1, 30) for row in rows) for line in lines]
        self.reference('chamber', chamber, rows[0], rows[-1] + 1)
        print(f'Folded chamber strips verified {len(chamber)} of 64')
        if cell is None and not smoke:
            pairs = [line for lines in self.shards(('pairs', row, row + 1) for row in range(16))
                     for line in lines]
            self.reference('pairs', pairs)
            print('Normal injectivity pair strips verified 16 of 16')

    def center(self, cell, smoke):
        if cell is None:
            commands = [('center', row, row + 1, 0, 8) for row in range(32)]
        else:
            row, col = cell
            commands = [('center', row, row + 1, col, col + 1)]
        leaves, visits, depth, displacement, tilt = 0, 0, 0, 0, 1 << 24
        for lines in self.shards(commands):
            cover = re.fullmatch(r'cover ([0-9]+) ([0-9]+) ([0-9]+)', lines[0])
            shift = re.fullmatch(r'displacement squared <= ([0-9]+) / 281474976710656', lines[1])
            cosine = re.fullmatch(r'tilt cosine >= ([0-9]+) / 16777216', lines[2])
            require(len(lines) == 3 and cover and shift and cosine, 'Invalid center record')
            count, attempts, deepest = map(int, cover.groups())
            require(count > 0 and attempts >= count, 'Empty center cover')
            leaves += count
            visits += attempts
            depth = max(depth, deepest)
            displacement = max(displacement, int(shift[1]))
            tilt = min(tilt, int(cosine[1]))
        summary = [f'cover {leaves} {visits} {depth}',
                   f'displacement squared <= {displacement} / {1 << 48}',
                   f'tilt cosine >= {tilt} / {1 << 24}']
        if cell is None:
            self.reference('center', summary)
            potential = self.run('cover', 0, 64)
            self.reference('potential', potential)
            cap = certificate()['cap']
            require(max(integer(line.split()[3]) for line in potential) <= cap, 'Base potential gate')
            print(f'Base potential upper {cap}')
        elif smoke:
            self.reference('potential', self.run('cover', 0, 1), 0, 1)
        print(*summary, sep='\n')

    def forcing(self, cell, smoke):
        cells = blocks(cell, smoke, 192, 12)
        target, model = certificate()['target'], certificate()['model']
        commands = [('certificate' if row == 0 else 'disk_check', row, row, left, right - 1,
                     f'1/{target}', 48, 384) for row, left, right in cells]
        seen = set()
        peak, speed, area_lower, area_upper, energy, leaves = 0, DEN, 0, 0, 0, 0
        for (row, left, right), lines in zip(cells, self.shards(commands)):
            require(len(lines) == right - left, f'Incomplete trace shard at {(row, left)}')
            for col, line in enumerate(lines, left):
                fields = line.split()
                prefix = ['DISK', model, str(row), str(col)] if row else ['PASS', '0', str(col)]
                require(len(fields) == (20 if row else 19) and fields[:len(prefix)] == prefix
                        and all(re.fullmatch(r'-?[0-9]+', field) for field in fields[len(prefix):])
                        and fields[5] == '384' and (row, col) not in seen,
                        f'Invalid trace record at {(row, col)}')
                seen.add((row, col))
                count = int(fields[4 if row else 3])
                trace = int(fields[6])
                gates = list(map(int, fields[8:14] if row else fields[9:15]))
                low, high, lower_energy, upper_energy = map(int, fields[-4:])
                require(count > 0 and 0 <= trace * target <= DEN and min(gates) > 0
                        and 0 < low <= high and 0 <= lower_energy <= upper_energy,
                        f'Invalid trace endpoints at {(row, col)}')
                peak = max(peak, trace)
                speed = min(speed, gates[1])
                area_lower += low
                area_upper += high
                energy += upper_energy
                leaves += count
        print(f'Trace cover {len(seen)} of {256 * 192} spans, {leaves} leaves')
        print(f'Trace upper {peak} / {DEN}')
        print(f'Speed lower {speed} / {DEN}')
        print(f'Reduced area interval [{area_lower}, {area_upper}] / {DEN}')
        print(f'Reduced squared trace upper {energy} / {DEN}')
        if cell is None and not smoke:
            require(len(seen) == 256 * 192, 'Incomplete trace cover')
            # full volume multiplier: 16 pi^4 for S^9, 8 pi^5 for S^11, with pi < 22/7
            (factor, sevens), (scale, square) = certificate()['volume'], certificate()['norm']
            require(target * peak <= DEN and factor * scale * energy < square * sevens * DEN,
                    'Physical trace gate failed')
            require(50 * speed > 49 * DEN and factor * area_upper <= certificate()['area'] * sevens * DEN,
                    'Geometric trace gate failed')
            print(f"Physical gates passed: {certificate()['gates']}")

    def containment(self, cell, smoke):
        cells = blocks(cell, smoke, 64, 64)
        commands = [('graph_table', TABLE, row, row + 1, left, right) for row, left, right in cells]
        leaves = count = 0
        for (row, left, right), lines in zip(cells, self.shards(commands)):
            require(len(lines) == right - left, f'Incomplete containment shard at {(row, left)}')
            for col, line in enumerate(lines, left):
                fields = line.split()
                require(len(fields) == 3, f'Invalid containment record at {(row, col)}')
                actual_row, actual_col, terminal = map(integer, fields)
                require((actual_row, actual_col) == (row, col) and terminal > 0,
                        f'Invalid containment record at {(row, col)}')
                leaves += terminal
                count += 1
        print(f'Graph containment {count} of {256 * 64} cells, {leaves} leaves')
        if cell is None and not smoke:
            require(count == 256 * 64, 'Incomplete graph table cover')
            maximum = max(values[5] for values in graph_table(self.run_dir / TABLE))
            expected, bound = certificate()['increment']
            require(maximum == expected and maximum < bound * (1 << 20), 'Potential transfer gate')
            print(f'Potential increase upper {maximum} / {1 << 20}')
            print(f"Center potential upper {certificate()['cap']} + {maximum} / {1 << 20} (with the base cover)")

    def index(self, cell, smoke):
        if smoke:
            print('Index evaluators compiled')
            return
        for denominator, lower_shift, trial_shift in ((256, 2, -2), (64, 0, 0)):
            for name, shift, mesh in (('lower', lower_shift, (512, 128, 8)),
                                      ('trial', trial_shift, (13, 10))):
                lines = self.run(name, *mesh, 'energy', denominator, shift=shift)
                self.reference(f'{name}-{denominator}', lines)
                print(f'{name} denominator {denominator} mass shift {shift:+d}')
                print(*lines, sep='\n')


def blocks(cell, smoke, width, stride):
    if cell is not None:
        row, col = cell
        return [(row, col, col + 1)]
    if smoke:
        return [(0, 0, 1), (1, 0, 1)]
    return [(row, left, min(width, left + stride)) for row in range(256)
            for left in range(0, width, stride)]


def main():
    parser = argparse.ArgumentParser(description='Replay the finite Cartan sphere certificate')
    parser.add_argument('--jobs', type=int, default=1, help='maximum concurrent builds or shards')
    parser.add_argument('--cxx', default='c++', help='C++17 compiler, GCC or Clang (default c++)')
    parser.add_argument('--gmp', metavar='PREFIX',
                        help='GMP installation prefix with include/gmpxx.h and lib/')
    parser.add_argument('--sphere', choices=SPHERES, default='9',
                        help='ambient sphere S^N of the certificate (default 9)')
    parser.add_argument('--stage', choices=STAGES)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--cell', type=int, nargs=2, metavar=('ROW', 'COLUMN'))
    selection.add_argument('--pair-strip', type=int, metavar='STRIP')
    selection.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.cell is not None:
        row, col = args.cell
        if args.stage not in GRIDS or not (0 <= row < GRIDS[args.stage][0] and
                                          0 <= col < GRIDS[args.stage][1]):
            parser.error('--cell requires valid zero-based row and column for a spatial stage')
    if args.pair_strip is not None and (args.stage != 'base' or not 0 <= args.pair_strip < 16):
        parser.error('--pair-strip requires --stage base and 0 <= STRIP < 16')

    global SPHERE
    SPHERE = args.sphere
    sys.stdout.reconfigure(line_buffering=True)
    os.chdir(HERE)
    verify_manifest()
    flags, gmp = compiler_flags(args.cxx, args.gmp)
    version = subprocess.run([args.cxx, '--version'], stdout=subprocess.PIPE, text=True,
                             env=environment(), check=True).stdout.splitlines()[0]
    print(f'Compiler {version}; flags', *flags, *gmp, flush=True)
    stages = (args.stage,) if args.stage else STAGES
    with TemporaryDirectory(prefix='.build-', dir='.') as work, ThreadPoolExecutor(args.jobs) as pool:
        replay = Replay(work, pool, args.cxx, flags, gmp)
        for stage in stages:
            print(f'[{stage}]', flush=True)
            began = time.monotonic()
            names = PROGRAMS[stage]
            if args.pair_strip is not None:
                names = ('pairs',)
            list(pool.map(replay.compile, names))
            if args.pair_strip is not None:
                row = args.pair_strip
                lines = replay.run('pairs', row, row + 1)
                replay.reference('pairs', lines, row, row + 1)
                print(*lines, sep='\n')
            else:
                cell = args.cell if not args.smoke or stage not in ('base', 'center') else (0, 0)
                getattr(replay, stage)(cell, args.smoke)
            print(f'[{stage}] finished in {time.monotonic() - began:.0f} s', flush=True)
    print('All selected checks passed')


if __name__ == '__main__':
    main()
