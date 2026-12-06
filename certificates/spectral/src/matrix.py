"""Read back both directed matrix comparisons."""

import math
import re
from array import array


ROWS, COLS = 256, 56
CELLS = ROWS * COLS
EDGES = (ROWS + 1) * COLS + ROWS * (COLS + 1)
FIELDS = ('variance', 'driftBound', 'upperPot', 'oscillation', 'tau', 'eta',
          'absoluteBound', 'minPrincipal00', 'minPrincipalDet', 'meanPivotLower')
SIZES = {'minus': 28472, 'plus': 14280}
TARGET = {'minus': (2, 28470), 'plus': (14278, 2)}


def check_record(root, sign, ref):
    size = SIZES[sign]
    label = 'lower' if sign == 'minus' else 'negative trial'
    log = (root / f'{sign}.log').read_text()
    pattern = (rf'reference ([0-9]+)/2\^160\n{label} size {size} negative ([0-9]+) positive ([0-9]+)\n'
               r'certified tables patches ([1-9][0-9]*) steps 16 rows 256 columns 56\n')
    match = re.fullmatch(pattern, log)
    if match is None or int(match[1]) != ref:
        raise ValueError(f'{sign} summary or reference mismatch')
    negative, positive, patches = map(int, match.groups()[1:])
    header, stride = (2 * EDGES, 59) if sign == 'minus' else (0, 20)
    record = root / f'{sign}.bin'
    count = header + CELLS * stride + size
    if record.stat().st_size != count * 8:
        raise ValueError(f'{sign} incomplete binary record')
    values = array('d')
    with record.open('rb') as stream:
        values.fromfile(stream, count)
    if not all(map(math.isfinite, values)):
        raise ValueError(f'{sign} nonfinite data')
    pivots = values[-size:]
    if negative + positive != size or (sum(value < 0 for value in pivots), sum(value > 0 for value in pivots)) != (negative, positive):
        raise ValueError(f'{sign} signature differs from the recorded pivots')
    summary = []
    if sign == 'minus':
        for name, index in zip(FIELDS, (0, 1, 2, 3, 4, 5, 6, 7, 8, 37)):
            bounds = values[header + index : count - size : stride]
            lower, upper = min(bounds), max(bounds)
            if name in ('variance', 'eta', 'minPrincipal00', 'minPrincipalDet', 'meanPivotLower') and lower <= 0:
                raise ValueError(f'Nonpositive {name}')
            if name in ('driftBound', 'tau', 'oscillation', 'absoluteBound') and lower < 0:
                raise ValueError(f'Negative {name}')
            summary.append(f'{name} range {lower.hex()} {upper.hex()}')
        summary.insert(0, f'witnesses {CELLS} original adjusted cells, 16 x 16 subtiles per cell, '
                       f'useUpper=false, {ROWS} focal Gram identity completions, {EDGES} shared edge intervals')
    return (negative, positive), patches, summary


