"""Separate check of the comparison inequalities. No primary checker imports."""

from collections import Counter
from itertools import product
from fractions import Fraction as F
from math_bounds import integers, high_exp, low_exp, log_min, log_max
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without optimization.")
Q = 10**14
EPS = F(1, 5 * 10**9)
U = F("2.93118")
CAP = F("18.75")


def money(x):
    return F(x, Q)


@lru_cache(50000)
def fee(p, z):
    assert 0 < p < 1 and -p / (1 - p) < z <= 1
    if z == 1:
        return -log_min(p)
    a = 1 - z
    b = a + z / p
    return (1 - p) * a * log_max(a) + p * b * log_max(b)


def incidence(w, n, ref):
    j, k = divmod(n, 6)
    assert j >= 0 and j < len(w)
    a, b, c = w[j]
    # Lexicographic order of the positions in the three targets.
    return ((a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a))[k][ref]


def check(file="witness.json"):
    bits = integers(file)
    v = [tuple(money(x) for x in row) for row in bits["planes"]]
    assert len(v) == 1 + len(bits["one"]) + len(bits["two"])
    assert all(len(a) == 3 and all(t > 0 for t in a) for a in v)
    assert v[0] == (U / 3,) * 3 and high_exp(U) < CAP
    two = integers("polynomials.json")
    three = integers("triples.json")
    pricecount = Counter()

    def recompute(i, g, weights):
        # Allocate each target's total allowance to corrections and
        # the three move prices. A column pays its own target in its price.
        assert g >= 0
        totals = [sum(money(m) for l, m in col) for col in weights]
        assert min(totals) > 0
        t = totals + [F(0)] * (3 - len(totals))
        room = [a + g * (a - b) + a * sum(t) for a, b in zip(v[i], v[i - 1])]
        price = room[:]
        for j, col in enumerate(weights):
            for l, m in col:
                assert m > 0
                for k in range(3):
                    u = money(m) * incidence(v, l, k)
                    room[k] -= u
                    if j != k:
                        price[k] -= u
        assert min(room) >= 0 and min(price) > 0
        return totals, price

    count = 0
    for i, entry in enumerate(bits["one"], 1):
        a, b, c = v[i]
        if not entry:
            count += 1
            assert sum(high_exp(-h) for h in v[i]) < 1
            continue
        tw, y, z, k, refs = entry
        assert sum(f for _, f in refs) == Q
        y, z = money(y), money(z)
        p = 1 - high_exp(-b) - high_exp(-c)
        assert 0 < y < 1 and 0 < z < 1
        r = money(tw)
        g = money(k)
        assert r > 0 and g >= 0 and all(m > 0 for _, m in refs)
        col = [sum(money(m) * incidence(v, u, j) for u, m in refs) for j in range(3)]
        opt = [x + r * x + g * (x - prev) for x, prev in zip(v[i], v[i - 1])]
        assert all(x > r * t for x, t in zip(opt, col))
        red = opt[0]
        others = [opt[h] - r * col[h] for h in [1, 2]]
        m = y * (1 - z) / z
        rho = (1 - z) * (-m - 1) - log_min(z)
        c0 = (1 + m) * low_exp(-m)
        price = high_exp(r * fee(p, 1) - red) + sum(
            high_exp(rho + r * fee(p, z) - b) for b in others
        )
        assert price < c0
    print(
        "Recounted",
        len(bits["one"]) - count,
        "one-column rows and",
        count,
        "empty degree regions.",
        flush=True,
    )

    def check_controls(i, node, points):
        index, k, *mix = node
        t, prices = recompute(i, money(k), mix)
        m = len(t)
        assert m in (2, 3)
        pricecount[m, index] += 1
        for p in points:
            if m == 2:
                assert 0 <= index < len(two)
                spec = two[index]
                theta, beta, g = (F(spec[h], 10**6) for h in ("tilt", "beta", "g"))
                base = F(spec["C"], 10**8)
                vals = [(1, 0, (1, theta)), (1, 1, (theta, 1)), (g, 2, (beta, beta))]
                vals.extend(
                    (F(1, 10**11), None, z)
                    for z in product((F(-268, 1000), F(268, 1000)), repeat=2)
                )
            else:
                spec = three[str(index)]
                theta, beta, neg, delta = (
                    F(spec[h], 1000) for h in ("theta", "q", "u", "sh")
                )
                base = F(spec["C"], 10**20)
                vals = []
                for j in range(3):
                    for a, b, weight, who in [
                        (1, theta, 1, j),
                        (-neg, 0, F(spec["lo"], 10**9), None),
                        (-neg, beta, F(spec["hi"], 10**9), None),
                    ]:
                        z = [b] * 3
                        z[j] = a
                        vals.append((weight * high_exp(delta * z[0]), who, z))
                vals.extend(
                    (F(1, 10**14), None, z)
                    for z in product((F(-1, 5), F(1, 5)), repeat=3)
                )
            val = F(0)
            for scale, idx, z in vals:
                logvalue = sum(h * fee(r, x) for h, r, x in zip(t, p, z))
                if idx is not None:
                    logvalue -= prices[idx]
                val += scale * high_exp(logvalue)
            assert val < base

    for i, tree in enumerate(bits["two"], 1 + len(bits["one"])):
        b, c, u = v[i]
        assert b == c
        low = (1 - high_exp(-u) - EPS) / 2
        high = high_exp(-b) + EPS
        assert low < high < 2 * low
        todo = [(tree, F(0), F(1))]
        intervals = []
        while todo:
            cur, x, y = todo.pop()
            if len(cur) == 2:
                left, right = cur
                todo.extend([(left, x, (x + y) / 2), (right, (x + y) / 2, y)])
                continue
            assert len(cur) == 4
            pp = [low + z * (high - low) for z in (x, y)]
            check_controls(i, cur, [(p, 2 * low - p) for p in pp])
            intervals.append((x, y))
        intervals.sort()
        assert intervals[0][0] == 0 and intervals[-1][1] == 1
        assert all(i[1] == j[0] for i, j in zip(intervals, intervals[1:]))
    print("Recounted", sum(pricecount.values()), "paired intervals.", flush=True)
    h = high_exp(-U / 3) + EPS
    assert F(1, 3) < h < F(1, 2)
    a = (F(1, 3),) * 3
    b = (h, (1 - h) / 2, (1 - h) / 2)
    c = (h, h, 1 - 2 * h)

    def area(nodes):
        a, b, c = nodes
        return abs((a[0] - b[0]) * (c[1] - b[1]) - (a[1] - b[1]) * (c[0] - b[0]))

    todo = [(bits["three"], [a, b, c])]
    covered = F(0)
    while todo:
        cur, p = todo.pop()
        if len(cur) == 4:
            i, j, left, right = cur
            assert 0 <= i < j < 3
            mid = tuple((x + y) / 2 for x, y in zip(p[i], p[j]))
            for ix, child in [(i, left), (j, right)]:
                nextp = list(p)
                nextp[ix] = mid
                todo.append((child, nextp))
            continue
        assert len(cur) == 5 and cur[1] == 0 and area(p) > 0
        covered += area(p)
        check_controls(0, cur, p)
    assert covered == area([a, b, c])
    print("Checked every signed test and the entire ordered region.")
    print("Cell counts", sorted(pricecount.items()))
    print("PASS")


if __name__ == "__main__":
    check()
