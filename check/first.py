import sys
from arith import *
from itertools import permutations

ORIENT = tuple(permutations(range(3)))


def plane(data):
    v = [tuple(map(q, s)) for s in data["planes"]]
    assert all(len(row) == 3 and min(row) > 0 for row in v)
    return v


def combination(v, pairs, mass=1):
    weights = [(i, q(a)) for i, a in pairs]
    assert all(type(i) is int and 0 <= i < 6 * len(v) and a > 0 for i, a in weights)
    if mass is not None:
        assert sum(a for i, a in weights) == mass
    return [
        sum((a * v[i // 6][ORIENT[i % 6][r]] for i, a in weights), F(0))
        for r in range(3)
    ]


def first(data, verbose=True):
    v = plane(data)
    singular = 0
    slack = [F(99)] * 3
    assert len(data["one"]) < len(v)
    for i, row in enumerate(data["one"], 1):
        x = v[i]
        p = 1 - ex(-x[1]) - ex(-x[2])
        assert p > 0
        if not row:
            assert p > ex(-x[0]), ("entropy", i)
            singular += 1
            continue
        tt, yy, zz, kk, ref = row
        t, y, z, k = map(q, (tt, yy, zz, kk))
        assert t > 0 and k >= 0 and 0 < y < 1 and 0 < z < 1
        col = combination(v, ref)
        a, b, c = [(1 + t + k) * u - k * r for u, r in zip(x, v[i - 1])]
        b -= t * col[1]
        c -= t * col[2]
        assert min(a, b, c) > 0
        B = -ln(y) - (1 - y) * (1 - z) + t * d(p, z)
        gaps = (
            a - t * col[0],
            a + t * ln(p) + ln(1 - y) - y * (1 - z) / z,
            1 - ex(B - b) - ex(B - c),
        )
        assert min(gaps) > 0, ("price", i, [float(a) for a in gaps])
        slack = list(map(min, slack, gaps))
    if verbose:
        print(
            "one-active tests",
            len(data["one"]) - singular,
            "entropy",
            singular,
            "gaps",
            *[display(r) for r in slack],
        )
    return v


if __name__ == "__main__":
    first(json.loads(Path(sys.argv[1]).read_text()))
