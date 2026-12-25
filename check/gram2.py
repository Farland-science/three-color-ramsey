"""Exact rational two-variable pointwise certificates. Python 3.10+.
Only integers are used. Run without -O. See notes for the supported tests.
"""

from math import comb, lcm
from pathlib import Path
from functools import lru_cache
import json

P = Path(__file__).resolve().parent
S = 10**19
M = 10**6
E = 1 << 240
eps = 10**11
B = 512
tau = 268000


@lru_cache(maxsize=400000)
def el(val, den):
    # Lower bound on exp(val/den), in units of 1/E.
    assert den > 0
    val = min(val, 200 * den)
    t = E + (val * E // (den << 55))
    assert t > 0
    for _ in range(55):
        t = (t * t) // E
    return t


def mat(a, b):
    return [[sum(s * t for s, t in zip(x, y)) for y in zip(*b)] for x in a]


def tr(a):
    return list(zip(*a))


def init(r):
    n = r["d"]
    assert 2 <= n <= 11
    z = [[0] * (n + 1) for _ in range(n + 1)]
    for i, j, q in r["coeff"]:
        assert 0 <= i and 0 <= j and 0 < i + j <= n and q >= 0 and z[i][j] == 0
        z[i][j] = q
    z[0][0] = r["C"] * (S // 10**8)
    assert 0 < r["C"] <= 10**8 and all(
        z[i][j] == z[j][i] for i in range(n + 1) for j in range(n + 1)
    )
    assert sum(map(sum, z)) < 100 * S
    # ρ M is past the maximum of M^n exp(-ρ M). For ρ=0.268 the
    # signed exponential in the matching quadrant beats 100 M^n.
    assert B * tau > n * M and el(B * tau, M) > eps * 100 * E * B**n
    D = lcm(*(comb(n, i) for i in range(n + 1)))
    conv = [
        [
            sum(
                comb(k, j)
                * (-B) ** (k - j)
                * (2 * B) ** j
                * comb(i, j)
                * (D // comb(n, j))
                for j in range(min(i, k) + 1)
            )
            for k in range(n + 1)
        ]
        for i in range(n + 1)
    ]
    arr = mat(mat(conv, z), tr(conv))
    left = [
        [comb(i, j) << (n - i) if j <= i else 0 for j in range(n + 1)]
        for i in range(n + 1)
    ]
    return arr, S * D * D, (left, [q[::-1] for q in left[::-1]])


def test(arr, den, lx, ly, w, D, n, tx, ty, g):
    # box [lx,lx+w]×[ly,ly+w] in units of 1/D
    high = max(map(max, arr))
    if high <= 0:
        return True
    d0 = max(lx, -lx - w, 0) + max(ly, -ly - w, 0)
    extra = el(d0 * tau, M * D) // eps
    m0 = lx * tx + ly * ty
    lower = el(m0, M * D) * g // M
    if (lower + extra) * den >= high * E:
        return True
    # Common affine tangent at the center, checked at the Bernstein nodes.
    base = el(2 * m0 + (tx + ty) * w, 2 * M * D)
    C = 2 * M * D * n
    factor0 = C - n * (tx + ty) * w
    scale = C * E * M
    rhs = extra * den * M * C
    grad = base * g * den
    for i, row in enumerate(arr):
        start = factor0 + 2 * i * tx * w
        for j, x in enumerate(row):
            if x * scale > rhs + grad * (start + 2 * j * ty * w):
                return False
    return True


def prove(r, limit=29):
    n = r["d"]
    arr, den, half = init(r)
    a, b, g = r["tilt"], r["beta"], r["g"]
    assert 0 < a < M and 0 < b < M and 0 < g <= 2 * M
    todo = [(arr, den, -1, -1, 0)]
    leaves = 0
    deep = 0
    while todo:
        v, d, x, y, k = todo.pop()
        if x > y:
            continue  # the swapped test of the other half is stronger
        deep = max(deep, k)
        if test(v, d, x * B, y * B, 2 * B, 1 << k, n, M, a, M) and test(
            v, d, x * B, y * B, 2 * B, 1 << k, n, b, b, g
        ):
            leaves += 1
            continue
        if k >= limit:
            raise ValueError(("unresolved", x * B, y * B, k, leaves))
        for u, A in enumerate(half):
            z = mat(A, v)
            for j, H in enumerate(half):
                if x * 2 + 2 * u > y * 2 + 2 * j:
                    continue
                todo.append(
                    (mat(z, tr(H)), d << (2 * n), 2 * x + 2 * u, 2 * y + 2 * j, k + 1)
                )
    return leaves, deep


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    r = json.loads((P / "polynomials.json").read_text())
    assert len(r) == 6
    for i in range(len(r)):
        try:
            print(i, prove(r[i]), flush=True)
        except ValueError as e:
            print("UNRESOLVED", i, e, flush=True)
            raise
    print("PASS")
