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


DIAGNOSTIC = re.compile(r'\b(?:fatal error|error):|cannot find -l|undefined reference to|No such file or directory')


def first_diagnostic(text):
    """The first line of a compiler, linker or loader message that states an error, else its last line."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    causes = [line for line in lines if DIAGNOSTIC.search(line)]
    return (causes or lines[-1:] or [''])[0]


def shown(path):
    """A path for display: bytes that are not UTF-8 are written as \\xNN escapes."""
    return os.fsencode(path).decode('utf-8', 'backslashreplace')


def dependencies(path, cwd):
    """The files of the rule in a dependency file written with -MD -MF path -MT target, as paths from cwd.
    GCC and Clang write 'target: file file ...', separated by spaces, with backslash-newline continuations; a space
    or tab after 2n+1 backslashes stands for n backslashes and that character (a space after 2n backslashes, for n
    backslashes ending the name; Clang leaves a tab unescaped), the last backslash before '#' quotes it, and '$$'
    stands for '$'. A line feed in a name is not escaped, so the file must hold exactly one rule; each listed file
    must exist."""
    lines = [line for line in Path(path).read_bytes().replace(b'\\\n', b' ').split(b'\n') if line.strip(b' ')]
    require(len(lines) == 1 and lines[0].startswith(b'target:'),
            f'{shown(path)} is not one dependency rule for "target" (a listed name may contain a line feed)')
    rule, names, name, i = lines[0][len(b'target:'):], [], bytearray(), 0
    while i < len(rule):
        c = rule[i:i + 1]
        if c == b'\\':
            j = i
            while rule[j:j + 1] == b'\\':
                j += 1
            following = rule[j:j + 1]
            if following in (b' ', b'\t'):
                name += b'\\' * ((j - i) // 2)
                if (j - i) % 2:
                    name += following
                    j += 1
            elif following == b'#':
                name += b'\\' * (j - i - 1) + b'#'
                j += 1
            else:
                name += rule[i:j]
            i = j
        elif c == b'$' and rule[i + 1:i + 2] == b'$':
            name += b'$'
            i += 2
        elif c == b' ':
            if name:
                names.append(bytes(name))
            name = bytearray()
            i += 1
        else:
            name += c
            i += 1
    if name:
        names.append(bytes(name))
    files = [os.path.join(cwd, os.fsdecode(name)) for name in names]
    for file in files:
        require(os.path.isfile(file), f'the dependency list names {shown(file)}, which is not a file')
    return files


def header_mismatch(files, directory):
    """None if the dependencies include gmpxx.h and every gmpxx.h among them, and every gmp.h when the directory
    has one, is a file of the directory; otherwise the first that is not."""
    names = ['gmpxx.h'] + (['gmp.h'] if Path(directory, 'gmp.h').is_file() else [])
    if not any(os.path.basename(file) == 'gmpxx.h' for file in files):
        return 'gmpxx.h is not among the dependencies'
    for file in files:
        if os.path.basename(file) in names and not os.path.samefile(os.path.dirname(file), directory):
            return f'{os.path.basename(file)} is read as {shown(file)}'
    return None


GMP_LIBRARIES = []
GMP_HEADERS = []


ELF_GMP = re.compile(r'libgmp(?:xx)?\.so(?:\.[0-9]+)*')
MACHO_GMP = re.compile(r'libgmp(?:xx)?(?:\.[0-9]+)*\.dylib')


def gmp_paths(tool, listing, cwd=None):
    """The GMP entries of an ldd (glibc) or otool -L listing, identified by the library's own name; a relative
    pathname is taken from cwd, where ldd ran. Only the loader's indentation (one tab) and the final note are
    removed from a line: ' (0x...)' for ldd, ' (compatibility version ...)' for otool. glibc lists a dependency
    recorded by pathname (absolute or relative) as that pathname and any other as 'soname => path'; a soname has
    no '/'. An entry 'S => path' with S a GMP soname gives path. Otherwise an entry whose last component is a GMP
    file name is a pathname if a '/' precedes its first ' => ', if it has none, or if it names an existing file,
    and else gives the path after ' => '."""
    cwd = os.getcwd() if cwd is None else cwd
    found = []
    for line in listing.split('\n'):
        entry = line[1:] if line.startswith('\t') else line
        if tool == 'ldd':
            entry = re.sub(r' \(0x[0-9a-fA-F]+\)$', '', entry)
            soname, arrow, target = entry.partition(' => ')
            if arrow and '/' not in soname and ELF_GMP.fullmatch(soname):
                found.append(target)
            elif '/' in entry and ELF_GMP.fullmatch(entry.rsplit('/', 1)[1]):
                pathname = '/' in soname or not arrow or os.path.isfile(os.path.join(cwd, entry))
                found.append(os.path.join(cwd, entry) if pathname else target)
        else:
            entry = re.sub(r' \(compatibility version [^()]*\)$', '', entry)
            if MACHO_GMP.fullmatch(entry.rsplit('/', 1)[-1]):
                found.append(entry)
    return found


def linked_gmp(binary, env):
    """The GMP shared libraries of a program: as the dynamic loader resolves them from the current directory (ldd,
    Linux), or as recorded in the program (otool -L, macOS). Names are kept as bytes (os.fsdecode)."""
    for tool in (['ldd', binary], ['otool', '-L', binary]):
        try:
            listing = os.fsdecode(subprocess.run(tool, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env).stdout)
        except OSError:
            continue
        found = gmp_paths(tool[0], listing)
        if found:
            return found
    return []


def gmp_probe(cxx, extra, headers):
    """None if a GMP test program builds with these flags, takes its GMP headers from the directory headers
    (unless it is None) according to the dependency list the compiler writes, and runs; otherwise why not.
    On success the GMP libraries of the test program are recorded."""
    with TemporaryDirectory() as probe:
        source = Path(probe, 'probe.cpp')
        source.write_text('#include <gmpxx.h>\nint main() {mpz_class value(1); return value != 1;}\n')
        env = environment(TMPDIR=probe)
        depend = [] if headers is None else ['-MD', '-MF', str(Path(probe, 'probe.d')), '-MT', 'target']
        result = subprocess.run([cxx, '-std=c++17', *extra, *depend, str(source), '-lgmpxx', '-lgmp',
                                 '-o', str(Path(probe, 'probe'))], env=env,
                                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, errors='replace')
        if result.returncode != 0:
            cause = first_diagnostic(result.stderr)
            return 'compiling or linking the test program failed' + (f' ({cause})' if cause else '')
        if headers is not None:
            try:
                mismatch = header_mismatch(dependencies(Path(probe, 'probe.d'), os.getcwd()), headers)
            except (OSError, ValueError) as error:
                mismatch = str(error)
            if mismatch is not None:
                return f'in the test program, {mismatch}'
        try:
            run = subprocess.run([str(Path(probe, 'probe'))], env=env, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.PIPE, text=True, errors='replace')
        except OSError as error:
            return f'the test program could not be started ({error})'
        if run.returncode != 0:
            cause = first_diagnostic(run.stderr)
            return f'the test program exited with status {run.returncode}' + (f' ({cause})' if cause else '')
        GMP_LIBRARIES[:] = linked_gmp(str(Path(probe, 'probe')), env)
        return None


def compiler_flags(cxx, gmp):
    macros = subprocess.run([cxx, '-x', 'c++', '-std=c++17', '-E', '-dM', '-'], input='',
                            stdout=subprocess.PIPE, text=True, errors='backslashreplace', env=environment(),
                            check=True).stdout.split('\n')
    defined = {line.split()[1] for line in macros if line.startswith('#define ')}
    if '__clang__' in defined:
        flags = ['-ffp-model=strict', '-ffp-contract=off', '-fno-fast-math']
    else:
        require('__GNUC__' in defined, f'{cxx} is neither Clang nor GCC')
        flags = ['-frounding-math', '-fsignaling-nans', '-ffp-contract=off', '-fno-fast-math']
    if defined & {'__x86_64__', '__i386__'}:
        flags += ['-msse2', '-mfpmath=sse']
    prefixes = [gmp] if gmp is not None else [None, *GMP_PREFIXES]
    failures = []
    for prefix in prefixes:
        if prefix is not None and not Path(prefix, 'include', 'gmpxx.h').is_file():
            if gmp:
                failures.append(f'{prefix}: no include/gmpxx.h')
            continue
        if prefix is None:
            headers, attempts, link = None, [[]], []
        else:
            # -isystem is added only if the compiler does not already read the prefix's headers: for a directory it
            # searches by default, -isystem would move it ahead of the C++ library's headers and break #include_next.
            # -Xlinker passes the run path as one argument, so a prefix may contain commas.
            headers = f'{prefix}/include'
            attempts = [[], ['-isystem', headers]]
            link = [f'-L{prefix}/lib', '-Xlinker', '-rpath', '-Xlinker', f'{prefix}/lib']
        for include in attempts:
            reason = gmp_probe(cxx, [*include, *link], headers)
            if reason is None:
                GMP_HEADERS[:] = [] if headers is None else [headers]
                return flags, [*include, *link]
        failures.append(f'default search path: {reason}' if prefix is None else f'{prefix}, with -isystem {headers}: {reason}')
    raise ValueError(f'{cxx} could not build and run a GMP test program ({"; ".join(failures) or "no GMP installation found"}); '
                     'use --cxx to select another compiler or --gmp PREFIX for another GMP installation')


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
        # With --gmp, the GMP headers of every program are checked in the dependency list the compiler writes.
        depend = ['-MD', '-MF', str(self.work / f'{name}.d'), '-MT', 'target'] if GMP_HEADERS else []
        subprocess.run([self.cxx, *flags, *self.gmp, *depend, f'src/{name}.cpp', '-lgmpxx', '-lgmp',
                        '-o', str(self.work / name)], env=self.env, check=True)
        if GMP_HEADERS:
            mismatch = header_mismatch(dependencies(self.work / f'{name}.d', os.getcwd()), GMP_HEADERS[0])
            require(mismatch is None, f'{name}: {mismatch}, not in the --gmp prefix')

    def run(self, name, *arguments):
        result = subprocess.run([str(self.work / name), *map(str, arguments)], cwd=self.run_dir, env=self.env,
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
            print(f"Center potential upper {certificate()['cap']} + {maximum} / {1 << 20} (conditional on the base potential bound checked by the center stage)")

    def index(self, cell, smoke):
        if smoke:
            print('Index evaluators compiled')
            return
        for denominator, lower_shift, trial_shift in ((256, 2, -2), (64, 0, 0)):
            for name, shift, mesh in (('lower', lower_shift, (512, 128, 8)),
                                      ('trial', trial_shift, (13, 10))):
                lines = self.run(name, *mesh, 'energy', denominator, shift)
                self.reference(f'{name}-{denominator}', lines)
                print(f'{name} denominator {denominator} mass shift {shift:+d}')
                print(*lines, sep='\n')
        print('Index forms evaluated with the bounds of graph.table, which the containment stage checks for this data')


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
    parser.add_argument('--cxx', default='c++', help='C++17 compiler, GCC or Clang: a name on PATH or an absolute path (default c++)')
    parser.add_argument('--gmp', metavar='PREFIX',
                        help='absolute GMP installation prefix with include/gmpxx.h, added to the search paths')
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

    # The compiler and the GMP prefix are fixed before this script changes directory: a compiler name without a
    # slash is looked up on PATH from the starting directory; any other path must be absolute.
    if '/' in args.cxx:
        if not os.path.isabs(args.cxx):
            parser.error('--cxx must be a compiler name on PATH or an absolute path')
    else:
        found = shutil.which(args.cxx)
        if found is None:
            parser.error(f'--cxx {args.cxx}: not found on PATH')
        # Joined, not normalized: '..' after a symbolic link must keep its filesystem meaning.
        args.cxx = found if os.path.isabs(found) else os.path.join(os.getcwd(), found)
    if args.gmp is not None:
        if not os.path.isabs(args.gmp):
            parser.error('--gmp must be an absolute path')
        if not re.fullmatch(r'/[A-Za-z0-9._+,/-]*', args.gmp):
            parser.error('--gmp must be an absolute path of letters, digits and . _ + , - / only, '
                         'so that it is passed literally as one search path and one run path entry')
    global SPHERE
    SPHERE = args.sphere
    sys.stdout.reconfigure(line_buffering=True)
    os.chdir(HERE)
    verify_manifest()
    flags, gmp = compiler_flags(args.cxx, args.gmp)
    version = subprocess.run([args.cxx, '--version'], stdout=subprocess.PIPE, text=True, errors='backslashreplace',
                             env=environment(), check=True).stdout.splitlines()[0]
    print(f'Compiler {shown(args.cxx)}: {version}; flags', *flags, *gmp, flush=True)
    print('GMP libraries of the test program (as the loader resolves them on Linux, as recorded on macOS):',
          ', '.join(map(shown, GMP_LIBRARIES)) or 'linked statically or not determined', flush=True)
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
                print(f'Pair strip {row}: every pair with the anchor in strip {row} at nonnegative angle and the target in the ordered chamber '
                      'passes one of the four pair tests; '
                      'the chord inequality also needs the chamber strips of the base stage')
            else:
                cell = args.cell if not args.smoke or stage not in ('base', 'center') else (0, 0)
                getattr(replay, stage)(cell, args.smoke)
            print(f'[{stage}] finished in {time.monotonic() - began:.0f} s', flush=True)
    print('All selected checks passed')


if __name__ == '__main__':
    main()
