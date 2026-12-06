import csv
import hashlib
import math
import re
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from cases import barrier_bounds, cases, geometry_bounds, records


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(token):
    require(re.fullmatch(r'[0-9]+', token) is not None, f'expected a decimal natural number, got {token!r}')
    return int(token)


def integer(token):
    require(re.fullmatch(r'-?[0-9]+', token) is not None, f'expected a decimal integer, got {token!r}')
    return int(token)


def rational(token):
    require(re.fullmatch(r'-?[0-9]+(/[0-9]*[1-9][0-9]*)?', token) is not None, f'expected a decimal rational, got {token!r}')
    return Q(token)


def dyadic(token):
    match = re.fullmatch(r'(-?)0x([0-9a-f]+)(?:\.([0-9a-f]+))?p([+-]?[0-9]+)', token)
    require(match, f'not a hexadecimal dyadic: {token}')
    sign, whole, digits, exponent = match.groups()
    digits = digits or ''
    return (-1 if sign else 1)*int(whole+digits, 16)*Q(2)**(int(exponent)-4*len(digits))


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def digest_list(path):
    result = {}
    for row in path.read_text().splitlines():
        value, name = row.split('  ')
        require(re.fullmatch('[0-9a-f]{64}', value) and name not in result, f'invalid digest entry: {name}')
        result[name] = value
    return result


def output_manifest(path):
    result = digest_list(path)
    require(set(result) == {f'{case}/{name}' for case in cases() for name in records(case)}, 'incomplete output manifest')
    return result


def read_sites():
    rows = list(csv.DictReader(Path('tables/ordinates.tsv').read_text().splitlines(), delimiter='\t'))
    require([natural(row['index']) for row in rows] == list(range(31)), 'site indices')
    names = ['tables/'+row['file'] for row in rows]
    require(names == [f'tables/ordinate-{pos:02d}.profile' for pos in range(31)], 'site profile order')
    return [integer(row['mantissa'])*Q(2)**integer(row['exponent']) for row in rows], names


def check_partition():
    expected = (Q(0), Q(1,3))
    for group in ('speed-', 'tube-'):
        bounds = [geometry_bounds(case) for case in cases() if case.startswith(group)]
        segments = [(Q(lo,den),Q(hi,den)) for lo,hi,den in bounds[:-1]]
        require(bounds[-1] == (3,3,7) and (segments[0][0], segments[-1][1]) == expected and
                all(lo < hi for lo,hi in segments) and all(a[1] == b[0] for a,b in zip(segments,segments[1:])), group+'parameter cover')
    for pos in range(131):
        lo, hi = barrier_bounds(f'barrier-{pos:03}')
        require((lo,hi) == (Q(pos,512),Q(pos+1,512)) if pos < 128 else
                lo <= Q(3,(7,9,11)[pos-128]) <= hi, 'end parameter cover')


def check_weights(path, case):
    rows = path.read_text().splitlines()
    window = rows[0].split()
    require(len(window) == 2, 'barrier window')
    left, right = map(rational, window)
    require((left,right) == tuple(barrier_bounds(case)) and 0 <= left < right <= 1, 'barrier window')
    sites, names = read_sites()
    require(len(rows) == 32, 'weight matrix size')
    evaluations = []
    for site in sites:
        point = (site-left)/(right-left)
        top, bottom = point.numerator, point.denominator
        evaluations.append(([math.comb(30,j)*top**j*(bottom-top)**(30-j) for j in range(31)], bottom**30))
    for index, (row, name) in enumerate(zip(rows[1:], names)):
        label, *fields = row.split()
        require(label == name and len(fields) == 31, 'weight row identity')
        weights = list(map(rational, fields))
        scale = math.lcm(*(value.denominator for value in weights))
        integers = [value.numerator*(scale//value.denominator) for value in weights]
        for pos, (vector, den) in enumerate(evaluations):
            require(sum(a*b for a,b in zip(integers,vector)) == (scale*den if pos == index else 0), 'non-cardinal Bernstein polynomial')


def check_case(case, directory, manifest):
    messages = []

    def gate(name, condition, detail=''):
        require(condition, name + (' '+detail if detail else ''))
        messages.append(f'{case} {name} PASS' + (' '+detail if detail else ''))

    require(set(entry.name for entry in directory.iterdir()) == set(records(case)), 'unexpected or missing output record')
    if case == 'fit':
        sites, _ = read_sites()
        gate('hSites.StrictMono', all(lo < hi for lo,hi in zip(sites, sites[1:])))
        gate('hSites.endpoints', (sites[0],sites[-1]) == (0,1))
        rows = (directory/'fit.cert').read_text().splitlines()
        require(len(rows) == 3 and rows[0] == 'hSites PASS' and rows[1].startswith('angle sum ') and rows[2] == 'angleCeiling PASS', 'fit record schema')
        gate('angleCeiling', 0 <= rational(rows[1][10:]) <= Q(501,1024))
    elif case.startswith('speed-'):
        fields = (directory/'conversion.cert').read_text().split()
        bounds = geometry_bounds(case)
        require(len(fields) == 15 and tuple(map(natural,fields[:3])) == bounds and natural(fields[3]) > 0, 'conversion record identity/cover')
        limits = (2,16,8,2,16,8,25,Q(161 if bounds == (3,3,7) else 164,256),4,10,64)
        labels = ('A','gradA','A-foot','C0','gradC0','C0-foot','shapeSquared','speedSquared','slopeSquared','lengthMass','lengthSquared')
        for index, (name, value, limit) in enumerate(zip(labels,map(dyadic,fields[4:]),limits)):
            gate('speedConversion.'+name, 0 <= value and (value < limit if index in (6,8,10) else value <= limit))
    elif case.startswith('tube-'):
        lines = (directory/'tube.cert').read_text().splitlines()
        bounds = geometry_bounds(case)
        require(len(lines) == 33, '32 radial rows required')
        witness = lines[0].split()
        require(len(witness) == 6 and witness[0] == 'witness' and tuple(map(natural,witness[1:4])) == bounds, 'witness identity')
        gate('heightWitness', Q(3,4) < dyadic(witness[4]) <= dyadic(witness[5]) < 1)
        maxima = [Q(0)]*6
        for number, line in enumerate(lines[1:]):
            fields = line.split()
            require(len(fields) == 12 and fields[0] == 'row' and tuple(map(natural,fields[1:5])) == (*bounds,number) and natural(fields[5]) > 0, 'tube row identity/cover')
            values = list(map(dyadic,fields[6:]))
            require(min(values) >= 0, 'negative norm upper bound')
            maxima = list(map(max,maxima,values))
        for name, value, limit in zip(('heightGradient','heightHessian','covariantThird','level','levelGradient'), maxima, (2,12,1536,96,24000)):
            gate('tensorBounds.'+name, value <= limit if name == 'heightHessian' else value < limit)
        gate('replay.strictHessianUpper', maxima[1] < 12)
        gate('replay.footAuxiliary', maxima[5] < 2)
    else:
        check_weights(directory/'weights.matrix', case)
        gate('BernsteinCardinals', True, '31 x 31 exact site evaluations')
        for mode in ('axial','binding','core'):
            process = subprocess.run(['bin/check-cover',mode,directory/(mode+'.cover')],text=True,capture_output=True)
            gate('endBarriers.'+mode if mode != 'core' else 'coreAreaAuxiliary', process.returncode == 0,
                 (process.stdout if process.returncode == 0 else process.stderr).strip())
    for name in records(case):
        gate('sha256:'+name, sha(directory/name) == manifest[f'{case}/{name}'])
    if case.startswith('tube-'):
        messages.append(f'{case} closedChart, sheetBounds, tensorBounds: gates passed during tube generation; record digest matched')
    elif case.startswith('speed-'):
        messages.append(f'{case} speedConversion.positiveMultipliers PASS')
        messages.append(f'{case} speedConversion PASS')
    elif case.startswith('barrier-'):
        messages.append(f'{case} endBarriers PASS')
    return messages
