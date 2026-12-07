from fractions import Fraction
from math import isqrt

from model import COUNTS, require
from nodes import SCALE


ROOTS = {
    'quarter': (3273058186385511636365586655323972146652217628937964763,
                195000367206876702273885970324699744665792551562282086460397,
                222104621517758639394316740519254792813046003163731386790355702,
                8684954961605410756759577982118817366133390192485394968055385304938),
    'physical': (1283057114821060821443050134726481718433980337585376295,
                 74143844455609780842539459558340119691847141978678313241475,
                 100729599384953562861573055268045291488829874100808380880733016,
                 3302229419737044659327685307400977333525035952000956968193812392716),
}
STATED = {'quarter': 46011597628838006359866888146900869070022272124964135311988932880610219316627196407329806135715754000041638654915417420,
         'physical': 7070527891252447403188209963788600454233726854652732161015075719598482615329359522343964866923220785349927008726422680}
FIELDS = ['forcingEnergy','weightedTraceSquared','strippedTraceSquared','traceGradSquared']


def check_values(family, energies, peaks):
    values = (Fraction(max(energies),SCALE), *peaks)
    for name, value, upper in zip(FIELDS,values,ROOTS[family]):
        require(value <= Fraction(upper,1 << 240)**2, f'{family}Nodes.{name}')
    return values


def reduce_family(family, batches):
    count = COUNTS[family]
    totals = [0] * count
    peaks = [Fraction(0)] * 3
    leaves = 0
    for span in range(512):
        for first in range(0,count,4):
            energies, bounds, size = batches[family,span,first]
            require(len(energies) == min(4,count-first) and len(bounds) == 3, 'incomplete batch')
            for offset, energy in enumerate(energies):
                totals[first+offset] += energy
            peaks = list(map(max,peaks,bounds))
            leaves += size
    require(leaves == (885645 if family == 'quarter' else 27494), 'nodal leaf count')
    values = check_values(family,totals,peaks)
    require(max(totals) == STATED[family], f'{family}: integral numerator stated in the nodal table of exposition/Cartan.pdf')
    for value, upper, exponent in zip(values,ROOTS[family], (-117,-86,-65,-35) if family=='quarter' else (-120,-88,-68,-38)):
        floor = isqrt((value.numerator << 480)//value.denominator)
        require(floor + (floor**2 * value.denominator < value.numerator << 480) == upper, 'upward root at scale 2^-240')
        require(Fraction(upper,1 << 240)**2 < Fraction(2)**exponent, 'strict power stated in the nodal table of exposition/Cartan.pdf')
    return [f'{family}Nodes.{name}' for name in FIELDS]
