from fractions import Fraction


def cases():
    return ['fit', *(f'speed-{index:03}' for index in range(144)),
            *(f'tube-{index:03}' for index in range(65)),
            *(f'barrier-{index:03}' for index in range(131))]


def geometry_bounds(case):
    group, number = case.split('-')
    index = int(number)
    if group == 'speed':
        if index < 16:
            return index, index + 1, 6144
        if index < 143:
            return index - 15, index - 14, 384
    elif group == 'tube' and index < 64:
        return index, index + 1, 192
    return 3, 3, 7


def barrier_bounds(case):
    index = int(case.split('-')[1])
    if index < 128:
        return Fraction(index, 512), Fraction(index + 1, 512)
    divisor = (7, 9, 11)[index - 128]
    return tuple(Fraction(3*65536 + offset, divisor*65536) for offset in (-1, 1))


def records(case):
    if case == 'fit':
        return ('fit.cert',)
    group = case.split('-')[0]
    if group == 'barrier':
        return ('weights.matrix', 'axial.cover', 'binding.cover', 'core.cover')
    return (('conversion.cert' if group == 'speed' else 'tube.cert'),)
