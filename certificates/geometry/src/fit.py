import csv
import math
import multiprocessing
import os
import re
import sys
from fractions import Fraction as Q
from pathlib import Path


def integer(token):
    pattern = rb'-?[0-9]+' if isinstance(token, bytes) else r'-?[0-9]+'
    if re.fullmatch(pattern, token) is None:
        raise ValueError(f'expected a decimal integer, got {token!r}')
    return int(token)


def inverse(sites):
    matrix = []
    for index, site in enumerate(sites):
        point = 2 * site - 1
        row = [Q(1), point]
        while len(row) < 31:
            row.append(2 * point * row[-1] - row[-2])
        matrix.append(row + [Q(index == col) for col in range(31)])
    for col in range(31):
        pivot = next(pos for pos in range(col, 31) if matrix[pos][col])
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        unit = [entry / matrix[col][col] for entry in matrix[col]]
        for pos, row in enumerate(matrix):
            matrix[pos] = unit if pos == col else [a - row[col]*b for a,b in zip(row,unit)]
    rows = []
    for row in matrix:
        values = row[31:]
        den = math.lcm(*(v.denominator for v in values))
        rows.append(([int(v * den) for v in values], den))
    return rows


def pair(line):
    fields = line.split()
    if len(fields) != 2:
        raise ValueError('expected mantissa and exponent')
    return tuple(map(integer, fields))


def maxima(band):
    count = 525 - min(3*band, 14)
    start = sum(525 - min(3*j, 14) for j in range(band))
    values = [[pair(line) for line in lines[start:start+count]] for lines in profiles]
    exponent = min(e for row in values for _, e in row)
    columns = list(zip(*[[m << (e-exponent) for m,e in row] for row in values]))
    return [Q(max(abs(sum(a*b for a,b in zip(weights, column))) for column in columns), den) * Q(2)**exponent for weights,den in modes]


if __name__ == '__main__':
    root = Path(sys.argv[1]); records = list(csv.DictReader((root/'ordinates.tsv').open(), delimiter='\t'))
    sites = [integer(row['mantissa'])*Q(2)**integer(row['exponent']) for row in records]
    if [row['index'] for row in records] != [str(pos) for pos in range(31)] or sorted(set(sites)) != sites or (sites[0], sites[-1]) != (0,1):
        sys.exit('hSites FAIL')
    print('hSites PASS', flush=True)
    modes = inverse(sites); profiles = []
    for row in records:
        header, stretch, *lines = (root/row['file']).read_bytes().splitlines()
        if header != b'CARTAN_BAND_FULL_Q1 512 13 96' or stretch.split() != [b'6646139978924579364519035301401723', b'-117'] or len(lines) != sum(525-min(3*j,14) for j in range(96)):
            sys.exit('angleCeiling FAIL: profile shape')
        profiles.append(lines)
    with multiprocessing.get_context('fork').Pool(min(96, len(os.sched_getaffinity(0)), int(os.environ.get('SLURM_CPUS_PER_TASK', '8')))) as pool:
        bands = pool.map(maxima, range(96), 1)
    total = sum((Q(4)**j-Q(4)**-j)*sum(column)/2 for j,column in enumerate(zip(*bands)))
    print('angle sum',total)
    if total > Q(501,1024):
        sys.exit('angleCeiling FAIL')
    print('angleCeiling PASS')
