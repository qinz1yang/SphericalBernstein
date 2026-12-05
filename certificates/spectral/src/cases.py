"""Exact spectralCase endpoints, with a stable one-based job number."""

from fractions import Fraction
from pathlib import Path


PACKET = Path(__file__).resolve().parents[1]


def endpoints(case):
    if 1 <= case <= 128:
        return case - 1, case, 16384
    if 129 <= case <= 317:
        return 3, 3, 2 * (case - 129) + 7
    raise ValueError('Expected a case number from 1 through 317')


def case_line(case):
    low, high, denominator = endpoints(case)
    return f'{case} {low}/{denominator} {high}/{denominator}'


def load(case):
    lines = (PACKET / 'CASES.txt').read_text().splitlines()
    if lines != [case_line(number) for number in range(1, 318)]:
        raise ValueError('CASES.txt differs from the 317 Lean cases')
    low, high, denominator = endpoints(case)
    upper = Fraction(high, denominator)
    cut = '11/50' if upper <= Fraction(1, 16) else '1/8'
    exponent = 4 if upper <= Fraction(1, 512) else 8 if upper <= Fraction(1, 16) else 12
    return low, high, denominator, cut, exponent


if __name__ == '__main__':
    for index in range(1, 318):
        print(case_line(index))
