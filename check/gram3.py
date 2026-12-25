"""Exact checker for a shifted polynomial in three coordinates."""

from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Assertions must stay enabled.")
S = 10**20
DEG = 9
M = 512
D = 1 << 140
TERMS = [(i, h - i) for h in range(DEG + 1) for i in range(h + 1)]


def mono_mul(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            h = tuple(u + v for u, v in zip(i, j))
            out[h] = out.get(h, 0) + a * b
    return out


def polynomial(data, chosen):
    # X=min(x+c,y,z). T is the mean of the other two shifted variables.
    # On a half-interval e=(chosen_half+b)/2, b in [0,1],
    # the other two shifted coordinates are X+e*2*(T-X), 2*T-X-e*2*(T-X).
    shift = F(data["sh"], 1000)
    orientation, left = chosen
    assert orientation in (0, 1) and left in (0, 1)
    one = {(0, 0, 0): F(1)}
    v = {(1, 0, 0): 1}
    w = {(1, 0, 0): 1 - left, (0, 1, 0): left, (1, 0, 1): -1, (0, 1, 1): 1}
    z = {(1, 0, 0): left - 1, (0, 1, 0): 2 - left, (1, 0, 1): 1, (0, 1, 1): -1}
    vars = [v, w, z] if orientation == 0 else [w, v, z]
    vars[0][0, 0, 0] = -shift
    powers = [[one] for _ in vars]
    for j in range(3):
        for i in range(DEG):
            powers[j].append(mono_mul(powers[j][-1], vars[j]))
    P = {(0, 0, 0): F(data["C"], S)}
    mass = P[(0, 0, 0)]
    assert 0 < mass < 1 and 0 <= shift <= 1
    for p in data["P"]:
        i, j, k, n = p
        assert min(i, j, k) >= 0 and j >= k and 1 <= i + j + k <= DEG and n > 0
        mass += F(n, S)
        for a, b, c in ((i, j, k), (i, k, j)):
            mon = mono_mul(mono_mul(powers[0][a], powers[1][b]), powers[2][c])
            for h, t in mon.items():
                P[h] = P.get(h, 0) + t * F(n, 2 * S)
    assert mass < 4
    # Convert the b-polynomial to Bernstein coefficients.
    for r in range(DEG + 1):
        C = {term: F(0) for term in TERMS}
        for (i, j, k), a in P.items():
            if k <= r:
                C[i, j] += a * F(comb(r, k), comb(DEG, k))
        H = lcm(*(v.denominator for v in C.values()))
        yield r, H, [int(H * C[i, j]) * M ** (i + j) for i, j in TERMS]


def transform(rx, ry):
    return [
        [
            (
                n,
                comb(a, i) * comb(b, j) * rx ** (a - i) * ry ** (b - j)
                << (DEG - a - b),
            )
            for n, (a, b) in enumerate(TERMS)
            if i <= a and j <= b
        ]
        for i, j in TERMS
    ]


T = [(i, j, transform(i, j)) for i in [-1, 1] for j in [-1, 1]]


@lru_cache(maxsize=300000)
def lower(n, d):
    q = D + (n * D) // (d << 36)
    assert q > 0
    for _ in range(36):
        q = q * q // D
    return q


def price(data):
    z, u, q = data["theta"], data["u"], data["q"]
    return [(1000, 2 * z, 10**9), (-u, 0, data["lo"]), (-u, 2 * q, data["hi"])]


def certify(data, r, H, coeff, maxdepth=28):
    tests = price(data)
    state = [(coeff, 0, 0, 1)]
    leaves = 0
    while state:
        row, x, y, d = state.pop()
        denom = 1000 * d
        L0 = Lx = Lt = 0
        for a, b, w in tests:
            val = a * x + b * y
            rad = (abs(a) + abs(b)) * M
            if rad > denom:
                L0 += lower(val - rad, denom) * w * denom
            else:
                e = lower(val, denom) * w
                L0 += e * denom
                Lx += e * a * M
                Lt += e * b * M
        R = 10**9 * D * denom
        K = H * d**DEG
        gap = K * L0 - R * row[0]
        if gap > 0 and gap > abs(K * Lx - R * row[2]) + abs(
            K * Lt - R * row[1]
        ) + R * sum(map(abs, row[3:])):
            leaves += 1
            continue
        if d > 1 << maxdepth:
            raise ArithmeticError(
                (r, x, y, d, "center numerator", row[0], "gap numerator", gap)
            )
        for rx, ry, op in T:
            xx = 2 * x + M * rx
            yy = 2 * y + M * ry
            if xx - yy > 2 * M:
                continue
            nxt = [sum(row[k] * u for k, u in t) for t in op]
            state.append((nxt, xx, yy, 2 * d))
    return leaves


def check(data, verbose=True):
    n = 0
    for x in [(0, 0), (1, 0), (1, 1)]:
        for r, H, w in polynomial(data, x):
            if x == (1, 1) and r == 0:
                continue
            k = certify(data, r, H, w)
            n += k
            if verbose:
                print(x, r, k, n, flush=True)
    print("PASS", n)
    return n
