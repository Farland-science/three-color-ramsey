"""Standalone exact inequalities. Run with python3 -B -S verify.py."""

from first import *
import gram2, gram3
from collections import Counter

DIR = Path(__file__).resolve().parent
SIZE = F(293118, 100000)
BASE = F(1875, 100)
eps = F(2, 10**10)


def read(name):
    def dictionary(items):
        result = dict(items)
        assert len(result) == len(items)
        return result

    def validate(x):
        if isinstance(x, list):
            return all(validate(y) for y in x)
        if isinstance(x, dict):
            return all(validate(y) for y in x.values())
        return type(x) is int

    result = json.loads((DIR / name).read_text(), object_pairs_hook=dictionary)
    assert validate(result)
    return result


P = read("polynomials.json")
R = read("triples.json")


def weights(v, i, node, m):
    poly, k0, *refs = node
    assert type(poly) is int and len(refs) == m
    k = q(k0)
    assert k >= 0 and (not k or (m == 2 and i > 0))
    t = [sum(q(w) for j, w in r) for r in refs]
    assert min(t) > 0 and sum(t) < (8 if m == 2 else 14)
    a = [(1 + k + sum(t)) * x - k * y for x, y in zip(v[i], v[i - 1])]
    for j in range(m):
        w = combination(v, refs[j], None)
        for h in range(3):
            if h != j:
                a[h] -= w[h]
        assert a[j] > 0
    # The coefficients on the diagonal include the unused budget.
    for j in range(m):
        assert a[j] >= combination(v, refs[j], None)[j], (i, j)
    assert min(a) > 0
    return poly, t, a


def two_cost(params, p):
    j, t, a = params
    assert min(p) > F(268, 1000) and max(p) < 1
    assert 0 <= j < len(P)
    g = P[j]
    z = F(g["tilt"], 10**6)
    b = F(g["beta"], 10**6)
    h = F(4 * 2**8, 10**11)
    for i in range(2):
        h += ex(-a[i] - t[i] * ln(p[i]) + t[1 - i] * d(p[1 - i], z))
    h += F(g["g"], 10**6) * ex(-a[2] + sum(u * d(v, b) for u, v in zip(t, p)))
    return F(g["C"], 10**8) - h


def three_cost(params, p):
    j, t, a = params
    g = R[str(j)]
    shift = F(g["sh"], 1000)
    u = F(g["u"], 1000)
    z = F(g["theta"], 1000)
    b = F(g["q"], 1000)
    assert min(p) > F(1, 5) and max(p) < 1
    h = F(8 * 2**14, 10**14)
    for i in range(3):
        for c, l, r, k in [
            (1, z, 1, a[i]),
            (-u, 0, F(g["lo"], 10**9), 0),
            (-u, b, F(g["hi"], 10**9), 0),
        ]:
            row = [l] * 3
            row[i] = c
            h += r * ex(
                row[0] * shift - k + sum(w * d(x, y) for w, x, y in zip(t, p, row))
            )
    return F(g["C"], 10**20) - h


def verify(data, polynomials=True, verbose=True):
    v = first(data, verbose)
    one = len(data["one"])
    assert len(v) == one + 1 + len(data["two"])
    assert v[0] == (SIZE / 3,) * 3 and ln(BASE) > SIZE
    for reference, targets, cap in [
        (894, (4, 1, 1), F(1192, 1000)),
        (1038, (2, 1, 1), F(1917, 1000)),
        (12181, (4, 4, 1), F(1929, 1000)),
        (12233, (2, 2, 1), F(2395, 1000)),
    ]:
        assert sum(x * y for x, y in zip(v[reference], targets)) < cap * targets[0]
    used2 = Counter()
    used3 = Counter()
    if verbose:
        print(
            "planes",
            len(v),
            "diagonal exponent",
            SIZE,
            "log base gap",
            display(ln(BASE) - SIZE),
            flush=True,
        )

    def pair(node, i, low, high, s):
        if len(node) == 2:
            mid = (low + high) / 2
            return min(pair(node[0], i, low, mid, s), pair(node[1], i, mid, high, s))
        q0 = weights(v, i, node, 2)
        used2[q0[0]] += 1
        assert low < high
        gap = min(two_cost(q0, (p, s - p)) for p in (low, high))
        assert gap > 0, (i, node[0], "pair")
        return gap

    margins = []
    for i, tr in enumerate(data["two"], one + 1):
        a, b, c = v[i]
        assert a == b
        s = 1 - ex(-c) - eps
        high = ex(-a) + eps
        assert 0 < s / 2 < high < s
        margins.append(pair(tr, i, s / 2, high, s))
    h = ex(-SIZE / 3) + eps
    assert F(1, 3) < h < F(1, 2)

    def triple(node, pts):
        if len(node) == 4:
            i, j, l, r = node
            assert type(i) is int and type(j) is int and 0 <= i < j < 3
            a, b = pts.copy(), pts.copy()
            a[i] = b[j] = tuple((x + y) / 2 for x, y in zip(pts[i], pts[j]))
            return min(triple(l, a), triple(r, b))
        q0 = weights(v, 0, node, 3)
        used3[q0[0]] += 1
        gap = min(three_cost(q0, u) for u in pts)
        assert gap > 0, ("triple", q0[0])
        return gap

    margin3 = triple(
        data["three"],
        [(F(1, 3),) * 3, (h, (1 - h) / 2, (1 - h) / 2), (h, h, 1 - 2 * h)],
    )
    if verbose:
        print(
            "pair leaves",
            sum(used2.values()),
            dict(used2),
            "minimum gap",
            display(min(margins)),
            flush=True,
        )
        print(
            "triple leaves",
            sum(used3.values()),
            dict(used3),
            "minimum gap",
            display(margin3),
            flush=True,
        )
    if polynomials:
        for i in sorted(used2):
            assert P[i]["d"] == 7
            print("two-variable polynomial", i, gram2.prove(P[i]), flush=True)
        for i in sorted(used3):
            g = R[str(i)]
            assert g["degree"] == 9 and 0 < g["theta"] < 1000 and 0 < g["q"] < 1000
            assert 0 < g["u"] and min(g["lo"], g["hi"]) > 0
            assert gram3.lower(100, 1) > gram3.D * 10**14 * 4 * 500**9
            print("three-variable polynomial", i, flush=True)
            gram3.check(g, verbose=False)
    return len(v)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions")
    verify(read("witness.json"))
    print("PASS")
