import argparse
from fractions import Fraction
import hashlib
from multiprocessing import get_context
import os
from pathlib import Path
import subprocess
import sys

from checks import check_values, reduce_family
from envelopes import reduce_cover
from model import COUNTS, INPUTS, RECORDS, angle_bound, grid_bytes, require, transform
from nodes import prepare_partition, produce, read_batch


PACKAGE = Path(__file__).resolve().parents[1]
KINDS = ('integral','derivative')
MODEL = ('quarter-grid.json','physical-grid.json','transform.bin')


def manifest(path):
    result = {}
    for row in path.read_text().splitlines():
        digest, name = row.split('  ')
        require(len(digest) == 64 and all(char in '0123456789abcdef' for char in digest) and name not in result, 'bad manifest')
        result[name] = digest
    return result


def all_cases():
    for span in range(512):
        for family, count in COUNTS.items():
            for first in range(0,count,4):
                yield family,span,first


def case_name(family,span,first):
    return f'{family}/{span}-{first}.cert'


def inventory():
    return {*MODEL, *(f'{kind}/quarter.{suffix}' for kind in KINDS for suffix in ('cert','leaves')), *(case_name(*case) for case in all_cases())}


EXPECTED = manifest(PACKAGE/'EXPECTED.sha256')


def digest(path):
    with path.open('rb') as stream:
        result = hashlib.sha256()
        for block in iter(lambda:stream.read(1024*1024),b''):
            result.update(block)
        return result.hexdigest()


def check_hash(name, path=None):
    require(digest(path if path is not None else RECORDS/name) == EXPECTED[name], 'SHA-256 '+name)


INPUT_MANIFEST_SHA256 = '5d12f5eb0e03f0d1c755a0f761c5341af5b6b02ca97457e6aad0efab78c7ccb0'


def load_inputs():
    source = PACKAGE.parent/'inputs'
    require(digest(source/'INPUTS.sha256') == INPUT_MANIFEST_SHA256, 'input manifest is not the released INPUTS.sha256')
    entries = manifest(source/'INPUTS.sha256')
    require(len(entries) == 37, 'input manifest must list 37 files')
    if not INPUTS.exists():
        INPUTS.symlink_to(source, target_is_directory=True)
    require(INPUTS.resolve() == source, 'unexpected input directory')
    for name, expected in entries.items():
        require(digest(INPUTS/name) == expected, 'input SHA-256 '+name)
    print(f'PASS inputs ({len(entries)} SHA-256 checks)',flush=True)


def build():
    source = PACKAGE/'src'
    parts = [(path.relative_to(source).as_posix(),digest(path)) for path in sorted(source.rglob('*')) if path.suffix in ('.cpp','.hpp','.inc','.sh')]
    version = subprocess.check_output(['/usr/bin/g++','--version'])
    key = hashlib.sha256(repr(parts).encode()+version).hexdigest()
    stamp = Path('bin/build.sha256')
    if not (stamp.is_file() and stamp.read_text() == key and all((Path('bin')/name).is_file() for name in ('nodal',*KINDS))):
        subprocess.run(['bash',source/'build.sh'],check=True)
        stamp.write_text(key)


def model(generate, force=False):
    for name in MODEL:
        path = RECORDS/name
        if generate and (force or not path.is_file()):
            pending = path.with_suffix('.partial')
            if name == 'transform.bin':
                transform(pending)
            else:
                pending.write_bytes(grid_bytes(name.split('-')[0]))
            check_hash(name,pending)
            pending.replace(path)
        check_hash(name)
        if name.endswith('.json'):
            require(path.read_bytes() == grid_bytes(name.split('-')[0]), 'parameter grid endpoint or node')
        print('PASS SHA-256 '+name,flush=True)
    require(angle_bound(RECORDS/'transform.bin') <= Fraction(501,1024), 'complex angle bound')
    sub_sum = Fraction(1,4)*(8+Fraction(1,8))/2
    require(sub_sum + Fraction(3,4) < (4-Fraction(1,4))/2, 'ellipse containment in the inscribed disk')
    print('PASS enclosed ellipse (cap 1/4, radius 8)',flush=True)


def envelope(kind, generate):
    folder = RECORDS/kind
    leaf = folder/'quarter.leaves'
    summary = folder/'quarter.cert'
    if generate:
        folder.mkdir(exist_ok=True)
        pending = [path.with_name(path.name+'.partial') for path in (leaf,summary)]
        with pending[1].open('wb') as stream:
            subprocess.run([f'bin/{kind}','0','1','4','12' if kind=='integral' else '32',pending[0]],stdout=stream,check=True)
        for src,dst in zip(pending,(leaf,summary)):
            check_hash(str(dst.relative_to(RECORDS)),src)
        for src,dst in zip(pending,(leaf,summary)):
            src.replace(dst)
    for path in (leaf,summary):
        name = str(path.relative_to(RECORDS))
        check_hash(name)
        print('PASS SHA-256 '+name,flush=True)
    return reduce_cover(kind,leaf,summary)


def batch(task):
    generate, case = task
    family,span,first = case
    name = case_name(*case)
    path = RECORDS/name
    try:
        if generate:
            pending = path.with_suffix('.partial')
            produce(*case,pending)
            check_hash(name,pending)
            pending.replace(path)
        else:
            check_hash(name)
        energies,peaks,count = read_batch(path,*case)
        check_values(family,energies,peaks)
        return case,(energies,peaks,count)
    except Exception as err:
        raise ValueError(f'{name}: {err}') from err


def run():
    parser = argparse.ArgumentParser(description='Regenerate and check nodal forcing records and parameter envelopes.')
    commands = parser.add_subparsers(dest='action')
    for action in ('all','prepare','verify'):
        commands.add_parser(action)
    env = commands.add_parser('envelope')
    env.add_argument('kind',choices=KINDS)
    block = commands.add_parser('span')
    block.add_argument('span',type=int,choices=range(512),metavar='SPAN')
    block.add_argument('slice',nargs='?',type=int,choices=range(3),metavar='SLICE')
    single = commands.add_parser('batch')
    single.add_argument('family',choices=COUNTS)
    single.add_argument('span',type=int,choices=range(512),metavar='SPAN')
    single.add_argument('first',type=int)
    args = parser.parse_args()
    action = args.action or 'all'
    cpus = int(os.environ.get('JOBS',len(os.sched_getaffinity(0))))
    require(1 <= cpus <= len(os.sched_getaffinity(0)), 'JOBS outside CPU affinity')
    require(set(EXPECTED) == inventory(), 'output manifest must contain exactly the 17415 required paths')
    load_inputs()
    if action != 'verify':
        build()
    RECORDS.mkdir(exist_ok=True)
    model(action != 'verify',action in ('all','prepare'))
    if action == 'prepare':
        print('PASS prepare',flush=True)
        return
    final = []
    if action in ('all','verify','envelope'):
        for kind in ([args.kind] if action=='envelope' else KINDS):
            final.extend(envelope(kind,action!='verify'))
    if action != 'envelope':
        if action in ('all','verify'):
            cases = list(all_cases())
        elif action == 'span':
            cases = [(family,args.span,first) for family,count in COUNTS.items() for first in range(0,count,4)
                     if args.slice is None or args.slice == (first//44 if family=='quarter' else 2)]
        else:
            require(0 <= args.first < COUNTS[args.family] and args.first % 4 == 0, 'invalid batch start')
            cases = [(args.family,args.span,args.first)]
        if action != 'verify':
            prepare_partition()
            for family in COUNTS:
                (RECORDS/family).mkdir(exist_ok=True)
        results = {}
        jobs = ((action!='verify',case) for case in cases)
        with get_context('fork').Pool(min(cpus,len(cases))) as workers:
            for case,result in workers.imap_unordered(batch,jobs):
                results[case] = result
                print('PASS SHA-256 and nodal cell checks '+case_name(*case),flush=True)
        if action in ('all','verify'):
            require({path.relative_to(RECORDS).as_posix() for path in RECORDS.rglob('*') if path.is_file()} == inventory(), 'missing or surplus output records')
            for family in COUNTS:
                final.extend(reduce_family(family,results))
    for label in final:
        print('PASS '+label,flush=True)
    if action in ('all','verify'):
        for name in ('quarterNodes','physicalNodes','integralEnvelope','derivativeEnvelope'):
            print('PASS '+name,flush=True)


def main():
    try:
        run()
    except (ValueError,OSError,KeyError,StopIteration,subprocess.SubprocessError) as error:
        sys.exit(f'FAIL {error}')
