from fractions import Fraction
from functools import lru_cache
import mmap
from pathlib import Path
import subprocess
import tempfile

from model import COUNTS, RECORDS, STRETCH, UNIT, cosine, grid, grid_hash, natural, require


SCALE = 1 << 512
CONTROL_UNIT = 1 << 192


def rectangles_complete(rectangles):
    unit = 1 << 40
    area = 0
    events = []
    for rd, ri, ad, ai in rectangles:
        require(0 <= rd <= 40 and 0 <= ad <= 40 and 0 <= ri < 1 << rd and 0 <= ai < 1 << ad, 'bad dyadic cell')
        width, height = unit >> rd, unit >> ad
        area += width * height
        for pos, sign in ((ri * width, 1), ((ri + 1) * width, -1)):
            events.append((pos, sign, ai * height, (ai + 1) * height))
    require(area == unit * unit, 'incomplete spatial partition')
    active = set()
    for _, sign, low, high in sorted(events):
        if sign == -1:
            active.remove((low, high))
        else:
            require(all(high <= bottom or top <= low for bottom, top in active), 'overlapping rectangles')
            active.add((low, high))
    require(not active, 'unterminated spatial partition')


def prepare_partition():
    boxes = [[] for _ in range(512)]
    for row in Path('inputs/partition.tsv').read_text().splitlines():
        fields = row.split()
        require(len(fields) == 5, 'partition row')
        span, rd, ri, ad, ai = map(natural, fields)
        require(0 <= span < 512, 'bad native span')
        boxes[span].append((rd, ri, ad, ai))
    folder = Path('tmp/partition')
    folder.mkdir(exist_ok=True)
    for span, group in enumerate(boxes):
        rectangles_complete(group)
        (folder / str(span)).write_text('dyadic start cells\n' + ''.join('%d %d %d %d\n' % box for box in group))


def weights(bounds):
    low, high = map(Fraction, bounds)
    center = low + high - 1
    previous, value = 1, center
    result = []
    for mode in range(31):
        if mode == 0:
            point = previous
        else:
            point = value
            previous, value = value, 2 * center * value - previous
        result.append((round(point * CONTROL_UNIT), 1 + (mode**2 * (high-low) * CONTROL_UNIT).__ceil__()))
    return result


@lru_cache(1)
def span_controls(span):
    result = []
    offset = 0
    with (RECORDS/'transform.bin').open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        for band in range(96):
            start = min(3 * band, 14)
            for row in range(max(span, start), span + 14):
                base = offset + (row-start) * 31 * 36
                result.append([(int.from_bytes(data[pos:pos+32], 'little', signed=True), int.from_bytes(data[pos+32:pos+36], 'little')) for pos in range(base, base+31*36, 36)])
            offset += (525-start) * 31 * 36
        require(offset == len(data), 'transform size')
    return result


def produce(family, span, first, output):
    end = min(first + 4, COUNTS[family])
    controls = span_controls(span)
    nodes = grid(family)['nodes']
    with tempfile.TemporaryDirectory(dir='tmp') as temp:
        batch = []
        for index in range(first, end):
            modes = weights(nodes[index])
            path = Path(temp)/str(index)
            with path.open('w') as stream:
                print('CARTAN_FULL_SPAN_BOX 512 13 96\n6646139978924579364519035301401723 -117', file=stream)
                print(span, 1, file=stream)
                for record in controls:
                    mid = sum(coef * weight for (coef, _), (weight, _) in zip(record, modes))
                    err = sum(abs(coef) * radius + error * (abs(weight) + radius) for (coef, error), (weight, radius) in zip(record, modes))
                    print(Fraction((mid-err)//CONTROL_UNIT, CONTROL_UNIT), Fraction(-((-(mid+err))//CONTROL_UNIT), CONTROL_UNIT), file=stream)
            batch.append(' '.join([str(index), *nodes[index], str(path)]))
        with output.open('w') as stream:
            print('REAL_NODAL_V1', grid_hash(family), span, first, end, 136, file=stream, flush=True)
            subprocess.run(['bin/nodal', str(span), '136', f'tmp/partition/{span}'], input='\n'.join(batch)+'\n', text=True, stdout=stream, check=True)


@lru_cache(1024)
def knot(index):
    lo, hi = cosine(index, 512)
    def physical(value):
        native = Fraction(UNIT - value, 2 * UNIT)
        return STRETCH * native / (1 - (1 - STRETCH) * native)
    return physical(hi), physical(lo)


@lru_cache(8192)
def geometry(span, rd, ri, ad, ai):
    left, right = knot(span), knot(span+1)
    bottom, top = Fraction(ai, 1 << ad), Fraction(ai+1, 1 << ad)
    return (left[0] + (right[0]-left[0])*Fraction(ri, 1 << rd), left[1] + (right[1]-left[1])*Fraction(ri+1, 1 << rd), (right[0]-left[1])/(1 << rd), bottom, top)


def read_batch(path, family, span, first):
    end = min(first+4, COUNTS[family])
    energies, peaks = [], [Fraction(0)] * 3
    rectangles, count = [], 0
    with path.open('rb') as stream:
        expected = f'REAL_NODAL_V1 {grid_hash(family)} {span} {first} {end} 136\n'.encode()
        require(next(stream) == expected, f'{path}: wrong grid, span, batch or precision')
        for row in stream:
            if row.startswith(b'node '):
                if energies:
                    rectangles_complete(rectangles)
                require(row == f'node {first+len(energies)}\n'.encode() and first+len(energies)<end, 'node identity')
                rectangles = []
                energies.append(0)
                continue
            tokens = row.split()
            require(all(token.isascii() and token.isdigit() for token in tokens), 'bad nodal leaf')
            fields = tuple(map(int,tokens))
            require(energies and len(fields) == 13 and min(fields) >= 0, 'bad nodal leaf')
            rd,ri,ad,ai,degree,energy,grad,norm2,_,_,_,sample,tail = fields
            require(rd <= 40 and ad <= 40 and ri < 1 << rd and ai < 1 << ad, 'cell bounds')
            require(degree == 0 or (7 < degree <= 192 and (degree & (degree-1) == 0 or (degree % 3 == 0 and (degree//3) & (degree//3-1) == 0))),
                    'quadrature order must be 0 or a supported order 7<n<=192')
            rectangles.append((rd,ri,ad,ai))
            energies[-1] += energy
            count += 1
            rlo,rhi,width,vlo,vhi = geometry(span,rd,ri,ad,ai)
            stripped = Fraction(max(1,2*degree)**2 * norm2, SCALE)
            gradient = Fraction(grad, SCALE)
            if degree:
                amplitude = Fraction(2*degree*(sample+2*tail), SCALE)
                slope = (degree-1)**2 * amplitude + Fraction((degree+4)**2*tail, SCALE)
                radial = amplitude + 4*rhi*slope/width
                angular = amplitude + 4*vhi*slope*(1 << ad)
                stripped = min(stripped, amplitude**2)
                gradient = min(gradient,(1-rlo)*vhi*radial**2+9*(1-vlo)*angular**2)
            peaks = list(map(max,peaks,(rhi*vhi*stripped,stripped,gradient)))
    rectangles_complete(rectangles)
    require(len(energies) == end-first, 'missing node')
    return energies, peaks, count
