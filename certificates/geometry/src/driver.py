import csv
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from cases import cases, records
from checks import check_case, check_partition, digest_list, output_manifest, read_sites, require, sha
from produce import produce


PACKAGE = Path(__file__).resolve().parents[1]


def workspace():
    identifier = os.environ.get('SLURM_JOB_ID', '')
    require(identifier.isascii() and identifier.isdigit(), 'set SLURM_JOB_ID to a private numeric job ID')
    job = Path('/dev/shm')/identifier
    require(job.resolve() == job, 'job directory must not redirect outside tmpfs')
    job.mkdir(mode=0o700, exist_ok=True)
    if 'CHART_WORK' in os.environ:
        work = Path(os.environ['CHART_WORK']).resolve()
        require(job in work.parents, 'CHART_WORK must be under /dev/shm/$SLURM_JOB_ID')
        work.mkdir(mode=0o700, parents=True, exist_ok=True)
    else:
        work = Path(tempfile.mkdtemp(prefix='chart-',dir=job))
    require(subprocess.check_output(['stat','-f','-c','%T',work],text=True).strip() == 'tmpfs', 'workspace is not tmpfs')
    return work


INPUT_MANIFEST_SHA256 = '5d12f5eb0e03f0d1c755a0f761c5341af5b6b02ca97457e6aad0efab78c7ccb0'


def install_inputs(source):
    require(sha(source/'INPUTS.sha256') == INPUT_MANIFEST_SHA256, 'input manifest is not the released INPUTS.sha256')
    manifest = digest_list(source/'INPUTS.sha256')
    require(len(manifest) == 37, 'input manifest must list 37 files')
    expected = {'tables/'+name: digest for name, digest in manifest.items()}
    for name, digest in manifest.items():
        require(sha(source/name) == digest, 'input SHA-256: '+name)
    for link, target in ((Path('tables'),source),(Path('auxiliary'),source)):
        if not link.exists():
            link.symlink_to(target, target_is_directory=True)
        require(link.resolve() == target, 'unexpected input directory: '+str(link))
    read_sites()
    with Path('tables/ordinates.tsv').open() as stream, Path('sites.family').open('w') as out:
        print('CARTAN_PARAMETER_NODAL_V1',file=out)
        for row in csv.DictReader(stream, delimiter='\t'):
            name = 'tables/'+row['file']
            require(row['sha256'] == expected[name], 'profile link mismatch')
            print(f"{row['mantissa']} {row['exponent']}\t{name}",file=out)


def main():
    command = sys.argv[1] if len(sys.argv) == 2 else 'all' if len(sys.argv) == 1 else ''
    identifiers = cases()
    if command == 'list':
        print('\n'.join(identifiers))
        return
    require(command in identifiers or command in ('all','check','build'), 'usage: run.sh [all|CASE|list|build|check]')
    source = PACKAGE.parent/'inputs'
    work = workspace()
    os.chdir(work)
    os.environ.update(TMPDIR=str(work/'tmp'), LC_ALL='C', OMP_NUM_THREADS='1')
    Path('tmp').mkdir(exist_ok=True)
    print('Record directory:', work/'records', file=sys.stderr, flush=True)
    install_inputs(source)
    expected = output_manifest(PACKAGE/'EXPECTED.sha256')
    check_partition()
    print('input SHA-256 PASS\nparameter domains PASS',flush=True)
    target = 'all' if command in ('all','check','build') else {'tube':'tube','speed':'conversion','barrier':'ends','fit':None}[command.split('-')[0]]
    if target is not None:
        subprocess.run(['bash',PACKAGE/'src/tools/build.sh',target],check=True)
    if command == 'build':
        print('build PASS')
        return
    all_cases = command in ('all','check')
    selected = identifiers if all_cases else [command]
    workers = min(len(os.sched_getaffinity(0)),int(os.environ.get('SLURM_CPUS_PER_TASK','8')))
    require(workers > 0, 'no allocated CPUs')
    base = Path('records'); base.mkdir(exist_ok=True)

    def one(case):
        directory = base/case
        try:
            if command != 'check':
                produce(case,directory)
            return '\n'.join(check_case(case,directory,expected))
        except Exception as error:
            raise ValueError(f'{case}: {error}') from error

    if 'fit' in selected:
        print(one('fit'),flush=True)
    others = [case for case in selected if case != 'fit']
    with ThreadPoolExecutor(workers) as pool:
        for report in pool.map(one,others):
            print(report,flush=True)
    if all_cases:
        require(set(entry.name for entry in base.iterdir()) == set(identifiers),'unexpected record directory')
        print('hSites PASS\nangleCeiling PASS\nclosedChart PASS\nsheetBounds PASS\ntensorBounds PASS\nspeedConversion PASS\ncylinderGeometry PASS\nendBarriers PASS')
    count = sum(len(records(case)) for case in selected)
    print(f'{len(selected)} case{"s" * (len(selected) != 1)}; {count} record{"s" * (count != 1)} PASS')


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        print(f'FAIL: {error}',file=sys.stderr,flush=True)
        sys.exit(1)
