from fractions import Fraction
from math import isqrt
import re

from model import natural, require


def dyadic(token):
    match = re.fullmatch(r'(-?)0x([0-9a-f]+)(?:\.([0-9a-f]+))?p([+-]?[0-9]+)', token)
    require(match is not None, 'expected finite hexadecimal dyadic')
    sign, whole, digits, exponent = match.groups()
    digits = digits or ''
    return (-1 if sign else 1) * int(whole+digits, 16) * Fraction(2)**(int(exponent)-4*len(digits))


def leaves(path):
    unit = 1 << 160
    with path.open() as stream:
        rows = iter(stream)
        current = next(rows, '').split()

        def visit(left, right, low, high, depth):
            nonlocal current
            require(current and depth <= 32, 'incomplete envelope cover')
            if tuple(map(natural, current[:4])) == (left,right,low,high):
                yield tuple(Fraction(edge,unit) for edge in (left,right,low,high)), current[4:]
                current = next(rows, '').split()
            elif depth % 2:
                middle = (low+high)//2
                yield from visit(left,right,low,middle,depth+1)
                yield from visit(left,right,middle,high,depth+1)
            else:
                middle = (left+right)//2
                yield from visit(left,middle,low,high,depth+1)
                yield from visit(middle,right,low,high,depth+1)

        for row in range(32):
            for col in range(8):
                yield from visit(row*unit//32,(row+1)*unit//32,col*unit//32,(col+1)*unit//32,0)
        require(not current and not stream.read(), 'surplus envelope cells')


def angle(wall):
    return (1-wall)*(1-4*wall)**2


def reduce_cover(kind, leaf_path, summary_path):
    count = 0
    mass = Fraction(0)
    maxima = [Fraction(0)] * 4
    highest, lowest, top_power = None, None, 0
    for edges, terms in leaves(leaf_path):
        left,right,bottom,top = edges
        vlo,vhi = angle(top),angle(bottom)
        require(0 <= left < right <= 1 and 0 <= vlo < vhi <= 1, 'spatial range')
        count += 1
        if kind == 'integral':
            require(len(terms) == 3, 'integral columns')
            low, high = map(dyadic, terms[:2])
            require(0 < low <= high, 'integralEnvelope.multiplierPositive')
            maxima[0] = max(maxima[0],high/low)
            highest = high if highest is None else max(highest,high)
            lowest = low if lowest is None else min(lowest,low)
            power = natural(terms[2])
            require(0 <= power <= 300, 'numerator exponent')
            top_power = max(top_power,power)
            root = Fraction(1+isqrt(int(right*vhi*(1 << 192))), 1 << 96)
            mass += 2*(right-left)*(vhi-vlo)*right**3*root*(1-left)*high**2*4**power
        else:
            ratio,osc,scalar,grad,low,high,rs,rt,vs,vt = map(dyadic,terms)
            require(0 < low <= high <= ratio*low, 'derivativeEnvelope.dividerPositive')
            require(min(osc,scalar,grad) >= 0 and rs <= rt and vs <= vt, 'invalid derivative enclosure')
            width_sq = 4*right**2*(1-left)*vhi*(rt-rs)**2 + 36*vhi**2*(1-vlo)*(vt-vs)**2
            require(width_sq <= osc**2, 'logarithmic derivative widths')
            maxima = list(map(max,maxima,(ratio,ratio*osc,scalar,grad)))
    expected_count = 17244 if kind == 'integral' else 6627
    require(count == expected_count, 'envelope leaf count')
    words = summary_path.read_text().split()
    require(words[:7] == ['0','1','4','visits',str(2*count-256),'leaves',str(count)], 'real domain or visit count')
    if kind == 'integral':
        require(len(words) == 19 and words[7::2] == ['upper','lower','ratio','divider_ratio','fiber_exp','squared_mass'], 'integral summary')
        require(all(re.fullmatch(r'-?(0x[0-9a-f]+(\.[0-9a-f]+)?p[+-]?[0-9]+|[0-9]+)', value) for value in words[8::2]), 'integral summary values')
        require(dyadic(words[8]) == highest and dyadic(words[10]) == lowest, 'integral summary extrema')
        require(top_power <= natural(words[16]) <= 300, 'integral summary exponent')
        require(maxima[0] <= dyadic(words[12]) <= 12, 'integralEnvelope.multiplierRatio')
        require(mass < Fraction(2**453,20), 'integralEnvelope.squaredIntegral')
        return ['integralEnvelope.positiveChart', 'integralEnvelope.multiplierPositive', 'integralEnvelope.multiplierRatio', 'integralEnvelope.squaredIntegral']
    require(len(words) == 7, 'derivative summary')
    names = ['dividerRatio','weightedRatioDerivative','frozenScalar','frozenGradient']
    for name, value, limit in zip(names,maxima,(32,49152,2**49,2**65)):
        require(value <= limit, 'derivativeEnvelope.'+name)
    return ['derivativeEnvelope.dividerPositive', *['derivativeEnvelope.'+name for name in names]]
