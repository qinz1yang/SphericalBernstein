import re
from fractions import Fraction as Q
def dyadic(text):
    match = re.fullmatch(r'(-?)0x([0-9a-f]+)(?:\.([0-9a-f]+))?p([+-]?[0-9]+)', text)
    if match is None:
        raise ValueError(f'expected a finite hexadecimal dyadic, got {text!r}')
    sign, whole, digits, exponent = match.groups()
    digits = digits or ''
    return (-1 if sign else 1) * Q(int(whole + digits, 16)) * Q(2)**(int(exponent) - 4*len(digits))


def natural(text):
    if re.fullmatch(r'[0-9]+', text) is None:
        raise ValueError(f'expected a decimal natural number, got {text!r}')
    return int(text)


def check_spectral_branch(fields, bounds):
    if (len(fields) != 10 or fields[:2] != ['covered','source'] or
            fields[2::2] != ['visits','leaves','min_descent','max_form_norm']):
        raise ValueError(f'Malformed spectral branch record for {bounds}')
    visits, leaves = map(natural, fields[3:6:2])
    if leaves < 512 or visits != 2*leaves-512:
        raise ValueError(f'Invalid spectral branch coverage for {bounds}')
    min_descent, max_form_norm = map(dyadic, fields[7:10:2])
    if min_descent < Q(1,1024):
        raise ValueError(f'Insufficient spectral branch descent for {bounds}')
    if not 0 <= max_form_norm < 4096:
        raise ValueError(f'Invalid spectral branch form norm for {bounds}')


def check_spectral_tail(mode, fields, upper, cut, exponent):
    if upper <= Q(1,512):
        expected = (Q(11,50), 4)
    elif upper <= Q(1,16):
        expected = (Q(11,50), 8)
    else:
        expected = (Q(1,8), 12)
    if (cut, exponent) != expected:
        raise ValueError(f'Wrong Proposition 18 cut or exponent at d_+={upper}')
    labels = ['covered','visits','positive','separated','maximum','allowed_lower']
    if len(fields) != 12 or fields[::2] != labels or fields[1] != mode:
        raise ValueError(f'Malformed {mode} tail record at d_+={upper}')
    visits, positive, separated = map(natural, fields[3:8:2])
    if positive <= 0 or separated < 0 or positive + separated < 128 or visits != 2*(positive+separated)-128:
        raise ValueError(f'Incomplete {mode} tail cover at d_+={upper}')
    maximum, allowed_lower = map(dyadic, fields[9:12:2])
    for name, value in (('maximum', maximum), ('allowed_lower', allowed_lower)):
        if mode == 'right':
            within_bound = value <= 9
        else:
            scaled = cut * (4*value/exponent + exponent)
            within_bound = scaled <= 0 or scaled**2 * (cut**2+upper) <= (3-5*cut**2)**2
        if not within_bound:
            raise ValueError(f'{mode} tail {name} exceeds Proposition 18 at d_+={upper}')
    if maximum > allowed_lower:
        raise ValueError(f'{mode} tail maximum exceeds allowed_lower at d_+={upper}')


