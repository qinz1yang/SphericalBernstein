import csv
import math
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from cases import barrier_bounds, cases, geometry_bounds, records


def integer(token):
    pattern = rb'-?[0-9]+' if isinstance(token, bytes) else r'-?[0-9]+'
    if re.fullmatch(pattern, token) is None:
        raise ValueError(f'expected a decimal integer, got {token!r}')
    return int(token)


def write_weights(case, path):
    index = list(csv.DictReader(Path('tables/ordinates.tsv').read_text().splitlines(), delimiter='\t'))
    sites = [integer(row['mantissa'])*Fraction(2)**integer(row['exponent']) for row in index]
    if len(sites) != 31 or sorted(set(sites)) != sites or (sites[0], sites[-1]) != (0, 1):
        raise ValueError('invalid interpolation sites')
    left, right = barrier_bounds(case)
    with path.open('w', encoding='ascii', newline='\n') as output:
        print(left, right, file=output)
        for pos, site in enumerate(sites):
            polynomial = [Fraction(1)]
            others = sites[:pos] + sites[pos + 1:]
            for other in others:
                polynomial = [base*(left-other) + shifted*(right-left)
                              for base, shifted in zip(polynomial+[0], [0]+polynomial)]
            denominator = math.prod(site-other for other in others)
            weights = [sum(polynomial[power]*math.comb(row, power)/math.comb(30, power)
                           for power in range(row+1))/denominator for row in range(31)]
            print('tables/' + index[pos]['file'], *weights, file=output)


def produce(case, directory):
    if case not in cases():
        raise ValueError(f'unknown case {case}')
    directory.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    for name in ('FULL_METRIC', 'FULL_SHIFT', 'SPLINE_PATH', 'PYTHONOPTIMIZE'):
        env.pop(name, None)
    env.update(KEEP_LINEAR='1', LC_ALL='C', OMP_NUM_THREADS='1')

    def run(name, *args):
        with (directory/name).open('wb') as output:
            process = subprocess.run(list(map(str, args)), env=env, stdout=output, stderr=subprocess.PIPE)
        if process.returncode:
            note = ' '.join(process.stderr.decode('ascii', 'replace').split()[-40:])
            raise ValueError(f'{name}: exit status {process.returncode}: {note}')

    if case == 'fit':
        run('fit.cert', sys.executable, '-B', Path(__file__).with_name('fit.py'), 'tables')
    elif case.startswith('barrier-'):
        matrix = directory/'weights.matrix'
        write_weights(case, matrix)
        for mode in ('axial', 'binding', 'core'):
            run(mode+'.cover', 'bin/ends', mode, '9/64', '121', matrix.resolve())
    else:
        bounds = geometry_bounds(case)
        if case.startswith('tube-'):
            run('tube.cert', 'bin/tube', *bounds, 0, 32)
        else:
            run('conversion.cert', 'bin/conversion', *bounds)
    return [directory/name for name in records(case)]


if __name__ == '__main__':
    produce(sys.argv[1], Path(sys.argv[2]))
