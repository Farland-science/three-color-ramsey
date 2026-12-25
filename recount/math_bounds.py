"""A second system of rational enclosures for the arithmetic recount.

Odd Taylor partial sums below the exponential, with fixed argument reduction.
The logarithm is expanded as -log(1-r), with 0 <= r <= 1/2.
"""

from fractions import Fraction
from functools import lru_cache
from math import factorial
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
ROOT = Path(__file__).resolve().parents[1] / "check"
SCALE = 10**44
N = 11
FACT = factorial(N)
STEPS = 16
COEFFICIENTS = [FACT // factorial(j) for j in range(N + 1)]


def integers(path):
    def strict_dict(items):
        out = dict(items)
        assert len(out) == len(items)
        return out

    def checked(x):
        if type(x) is list:
            return all(map(checked, x))
        if type(x) is dict:
            return all(map(checked, x.values()))
        return type(x) is int

    data = json.loads((ROOT / path).read_text(), object_pairs_hook=strict_dict)
    assert checked(data)
    return data


@lru_cache(maxsize=160000)
def exp_below(a, b):
    """Integer lower bound in units of 1/SCALE, including for negative a."""
    assert b > 0
    a = min(a, 120 * b)
    b *= 1 << STEPS
    # Taylor's remainder is nonnegative since N+1 is even.
    num, power = 1, 1
    for z in reversed(COEFFICIENTS[:-1]):
        power *= b
        num = num * a + z * power
    assert power == b**N and num > 0
    lower = num * SCALE // (power * FACT)
    for _ in range(STEPS):
        lower = lower**2 // SCALE
    return lower


def low_exp(x):
    return Fraction(exp_below(x.numerator, x.denominator), SCALE)


def high_exp(x):
    # The start is rounded upward on a new grid to avoid denominator growth.
    lower = exp_below(-x.numerator, x.denominator)
    assert lower > 0
    return Fraction((SCALE * SCALE + lower - 1) // lower, SCALE)


def unit_log(a, b):
    assert b <= a <= 2 * b
    # -log(1-r) with r=(a-b)/a. The error in the tail is below a unit.
    assert SCALE * 2 < 161 * (1 << 161)
    lo = hi = SCALE
    left = right = 0
    for k in range(1, 161):
        lo = lo * (a - b) // a
        hi = (hi * (a - b) + a - 1) // a
        left += lo // k
        right += (hi + k - 1) // k
    return left, right + 1


MIN_L2, MAX_L2 = unit_log(2, 1)


@lru_cache(maxsize=100000)
def ln_bounds(x):
    assert isinstance(x, (Fraction, int)) and x > 0
    a, b = x.numerator, x.denominator
    if a < b:
        low, high = ln_bounds(Fraction(b, a))
        return -high, -low
    e = 0
    while a >= 2 * b:
        e += 1
        b *= 2
    low, high = unit_log(a, b)
    return Fraction(low + e * MIN_L2, SCALE), Fraction(high + e * MAX_L2, SCALE)


def log_min(x):
    return ln_bounds(x)[0]


def log_max(x):
    return ln_bounds(x)[1]
