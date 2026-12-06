from contextlib import ExitStack
from fractions import Fraction
from functools import cache
from hashlib import sha256
import csv
import json
from math import isqrt
import re
from pathlib import Path
from struct import pack


RECORDS = Path('records')
INPUTS = Path('inputs')
UNIT = 1 << 224
STRETCH = Fraction(6646139978924579364519035301401723, 2**117)
COUNTS = {'quarter': 129, 'physical': 4}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(token):
    require(isinstance(token, str) and re.fullmatch(r'[0-9]+', token) is not None, f'expected a decimal natural number, got {token!r}')
    return int(token)


def integer(token):
    pattern = rb'-?[0-9]+' if isinstance(token, bytes) else r'-?[0-9]+'
    require(re.fullmatch(pattern, token) is not None, f'expected a decimal integer, got {token!r}')
    return int(token)


@cache
def cosine(index, order):
    if index == 0:
        return UNIT, UNIT
    if 2 * index > order:
        low, high = cosine(order - index, order)
        return -high, -low
    if 2 * index == order:
        return 0, 0
    require(order % 2 == 0, 'not a power-of-two order')
    low, high = cosine(index, order // 2)
    square = (UNIT + high) * UNIT // 2
    upper = isqrt(square)
    return isqrt((UNIT + low) * UNIT // 2), upper + (upper * upper < square)


@cache
def grid(family):
    if family == 'quarter':
        nodes = []
        for index in range(129):
            low, high = cosine(index, 128)
            nodes.append([str(Fraction(UNIT - high, 8 * UNIT)), str(Fraction(UNIT - low, 8 * UNIT))])
        require(nodes[0] == ['0', '0'] and nodes[-1] == ['1/4', '1/4'], 'quarter endpoints')
        return dict(denominator=4, subdivisions=1, order=128, nodes=nodes)
    require(family == 'physical', 'unknown family')
    dims = list(range(8, 35, 2))
    return dict(dimensions=dims, nodes=[[str(Fraction(3, dim - 1))] * 2 for dim in dims])


@cache
def grid_bytes(family):
    return (json.dumps(grid(family), indent=2) + ('\n' if family == 'quarter' else '')).encode()


@cache
def grid_hash(family):
    return sha256(grid_bytes(family)).hexdigest()


def inverse(nodes):
    rows = []
    for index, site in enumerate(nodes):
        argument = 2 * site - 1
        row = [1, argument]
        while len(row) < len(nodes):
            row.append(2 * argument * row[-1] - row[-2])
        rows.append(row + [Fraction(index == col) for col in range(len(nodes))])
    for col in range(len(nodes)):
        pivot = next(idx for idx in range(col, len(nodes)) if rows[idx][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = [Fraction(value) / rows[col][col] for value in rows[col]]
        for pos, row in enumerate(rows):
            if pos != col:
                rows[pos] = [a - row[col] * b for a, b in zip(row, rows[col])]
    return [row[len(nodes):] for row in rows]


def transform(output):
    unit = 1 << 192
    with (INPUTS / 'ordinates.tsv').open() as index:
        records = list(csv.DictReader(index, delimiter='\t'))
    require(len(records) == 31, 'requires 31 ordinate files')
    nodes = [integer(row['mantissa']) * Fraction(2) ** integer(row['exponent']) for row in records]
    require(sorted(set(nodes)) == nodes and nodes[0] == 0 and nodes[-1] == 1, 'fit sites')
    weights = [[round(unit * weight) for weight in row] for row in inverse(nodes)]
    norms = [sum(map(abs, row)) for row in weights]
    with ExitStack() as stack:
        dest = stack.enter_context(output.open('wb'))
        files = []
        for idx, record in enumerate(records):
            require(record['index'] == str(idx) and record['file'] == f'ordinate-{idx:02}.profile', 'ordinate index')
            path = INPUTS / record['file']
            require(sha256(path.read_bytes()).hexdigest() == record['sha256'], 'ordinate digest')
            stream = stack.enter_context(path.open('rb'))
            require(next(stream).strip() == b'CARTAN_BAND_FULL_Q1 512 13 96', 'ordinate header')
            fields = next(stream).split()
            require(len(fields) == 2, 'spline stretch')
            mantissa, exponent = map(integer, fields)
            require(mantissa * Fraction(2) ** exponent == STRETCH, 'spline stretch')
            files.append(stream)
        for band in range(96):
            for _ in range(min(3 * band, 14), 525):
                values = []
                for stream in files:
                    fields = next(stream).split()
                    require(len(fields) == 2, 'ordinate row')
                    mantissa, exponent = map(integer, fields)
                    shift = exponent + 192
                    values.append(mantissa << shift if shift >= 0 else mantissa >> -shift)
                total = sum(map(abs, values))
                for row, norm in zip(weights, norms):
                    middle = sum(a * b for a, b in zip(row, values)) >> 192
                    radius = 1 + ((total + norm + 31 + unit - 1) >> 192)
                    dest.write(middle.to_bytes(32, 'little', signed=True) + pack('<I', radius))
        require(all(not stream.read().strip() for stream in files), 'trailing ordinate data')


def angle_bound(path):
    sums = [0] * 31
    with path.open('rb') as stream:
        for band in range(96):
            peaks = [0] * 31
            block = stream.read((525 - min(3 * band, 14)) * 31 * 36)
            require(len(block) == (525 - min(3 * band, 14)) * 31 * 36, 'short transform')
            for start in range(0, len(block), 36):
                middle = int.from_bytes(block[start:start+32], 'little', signed=True)
                radius = int.from_bytes(block[start+32:start+36], 'little')
                mode = (start // 36) % 31
                peaks[mode] = max(peaks[mode], abs(middle) + radius)
            sums = [old + peak for old, peak in zip(sums, peaks)]
        require(not stream.read(1), 'long transform')
    return sum(total * (Fraction(4)**mode - Fraction(4)**-mode) for mode, total in enumerate(sums)) / (2 << 192)
