"""Rational enclosures. All elementary bounds use integer arithmetic."""

from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Checks require assertions")
S = 10**20
W = 10**36
E = 1 << 224
R = 60


def ceil(n, d):
    return -((-n) // d)


def exact(q):
    if isinstance(q, float):
        raise TypeError("Use a decimal string or Fraction, not a binary float")
    return F(q)


def exp_floor(a, b):
    """An integer <= E exp(a/b)."""
    assert b > 0
    t = E + (a * E // (b << R))
    assert t > 0
    for _ in range(R):
        t = t * t // E
    return t


def exp_upper(a, b):
    """Upper bound on exp(a/b) in units of 1/W."""
    z = exp_floor(-a, b)
    assert z > 0
    return ceil(E * W, z)


def log_unit(x, y):
    """Bounds in units of 1/W for log(x/y) when 1 <= x/y <= 2."""
    assert 0 < y <= x <= 2 * y
    lo = (x - y) * W // (x + y)
    hi = ceil((x - y) * W, x + y)
    a, b = lo, hi
    low2 = lo * lo // W
    high2 = ceil(hi * hi, W)
    lower = u = 0
    for i in range(1, 100, 2):
        lower += 2 * a // i
        u += ceil(2 * b, i)
        a = a * low2 // W
        b = ceil(b * high2, W)
    return lower, u + 1


assert 18 * W < 8 * 101 * 3**101
LOG2 = log_unit(2, 1)


def log_int(x, y):
    """Bounds in units of 1/W for log(x/y), positive integer x,y."""
    assert x > 0 and y > 0
    k = x.bit_length() - y.bit_length()
    if k < 0:
        x <<= -k
    else:
        y <<= k
    if x < y:
        x *= 2
        k -= 1
    assert y <= x < 2 * y
    a, b = log_unit(x, y)
    p, q = LOG2 if k >= 0 else LOG2[::-1]
    return a + k * p, b + k * q


def display(q):
    """Truncate an exact nonnegative rational for the replay log."""
    x = F(q)
    assert x >= 0
    a, b = divmod((x.numerator * 10**16) // x.denominator, 10**16)
    return f"{a}.{b:016d}"


M = 10**14


def q(x):
    assert type(x) is int
    return F(x, M)


def ex(x):
    return F(exp_upper(x.numerator, x.denominator), W)


def log_bounds(x):
    return tuple(F(i, W) for i in log_int(x.numerator, x.denominator))


def ln(x):
    return log_bounds(x)[0]


def up(x):
    return log_bounds(x)[1]


@lru_cache(50000)
def d(p, z):
    assert 0 < p < 1 and -p / (1 - p) < z <= 1
    if z == 1:
        return -ln(p)
    r = p + (1 - p) * z
    return r * up(r / p) + (1 - r) * up(1 - z)
