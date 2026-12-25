"""Independent pointwise recount by exact interpolation on Cartesian grids.

The two-dimensional tests use a local power basis. The three-dimensional tests
are reconstructed from direct evaluations and use a tensor Bernstein basis.
"""

from fractions import Fraction as F
from math import comb, lcm
from math_bounds import integers, exp_below, SCALE

if not __debug__:
    raise SystemExit("Run without -O.")
RADIUS = 512
UNIT = 10**6
PRICE = 10**12


def inverse(mat):
    """Invert the interpolation matrix, clearing one common denominator."""
    size = len(mat)
    a = [list(row) + [F(i == j) for j in range(size)] for i, row in enumerate(mat)]
    for k in range(size):
        idx = next(i for i in range(k, size) if a[i][k])
        a[k], a[idx] = a[idx], a[k]
        div = a[k][k]
        a[k] = [t / div for t in a[k]]
        for i in range(size):
            if i != k:
                a[i] = [u - v * a[i][k] for u, v in zip(a[i], a[k])]
    x = [row[size:] for row in a]
    d = lcm(*(p.denominator for row in x for p in row))
    assert all(
        sum(y * z for y, z in zip(v, w)) == int(i == j)
        for i, v in enumerate(mat)
        for j, w in enumerate(zip(*x))
    )
    return [[int(d * z) for z in r] for r in x], d


def reconstruction(n, power):
    mat = []
    for i in range(n + 1):
        y = F(i, n)
        if power:
            mat.append([(2 * y - 1) ** j for j in range(n + 1)])
        else:
            mat.append([comb(n, j) * y**j * (1 - y) ** (n - j) for j in range(n + 1)])
    return inverse(mat)


def products(matrix, table):
    return [
        [sum(a * b for a, b in zip(row, col)) for col in zip(*table)] for row in matrix
    ]


def apply_both(matrix, values):
    return list(zip(*products(matrix, list(zip(*products(matrix, values))))))


def transfer(n, power):
    """Which old coefficients contribute to each child coefficient?"""
    maps = []
    for sign in (-1, 1):
        one = []
        for i in range(n + 1):
            if power:
                row = [
                    (j, comb(j, i) * sign ** (j - i) * 2 ** (n - j))
                    for j in range(i, n + 1)
                ]
            elif sign < 0:
                row = [(j, comb(i, j) * 2 ** (n - i)) for j in range(i + 1)]
            else:
                row = [(j, comb(n - i, n - j) * 2**i) for j in range(i, n + 1)]
            one.append(row)
        maps.append((sign, one))
    return maps


def product_sparse(mm, arr):
    cols = list(zip(*arr))
    return [[sum(f * col[j] for j, f in row) for col in cols] for row in mm]


def lower_planes(terms, x, y, d):
    """Return an affine lower estimate on a square in local [-1,1]^2."""
    central = left = right = 0
    q = d * UNIT
    for price, alpha, beta in terms:
        arg = alpha * x + beta * y
        rad = (abs(alpha) + abs(beta)) * RADIUS
        if rad * 4 > 3 * q:
            central += q * price * exp_below(arg - rad, q)
        else:
            e = price * exp_below(arg, q)
            central += q * e
            left += alpha * e * RADIUS
            right += beta * e * RADIUS
    return central, left, right, PRICE * q * SCALE


def test(coeffs, den, terms, power, x, y, d):
    c, a, b, unit = lower_planes(terms, x, y, d)
    if power:
        rest = (
            sum(map(abs, coeffs[0][2:]))
            + sum(map(abs, coeffs[1][1:]))
            + sum(sum(map(abs, row)) for row in coeffs[2:])
        )
        return (
            c * den - unit * coeffs[0][0]
            > abs(den * a - unit * coeffs[1][0])
            + abs(den * b - unit * coeffs[0][1])
            + unit * rest
        )
    n = len(coeffs) - 1
    top = max(map(max, coeffs))
    if top <= 0 or top * unit < (c - abs(a) - abs(b)) * den:
        return True
    for i, row in enumerate(coeffs):
        v = (n * c + (2 * i - n) * a - n * b) * den
        z = 2 * b * den
        for j, f in enumerate(row):
            if f * (unit * n) >= v + z * j:
                return False
    return True


def certify(mat, den, checks, power):
    n = len(mat) - 1
    moves = transfer(n, power)
    todo = [(mat, den, 0, 0, 1)]
    count = 0
    while todo:
        poly, base, x, y, d = todo.pop()
        if all(test(poly, base, t, power, x, y, d) for t in checks):
            count += 1
            continue
        assert d < 2**34, (x / d, y / d)
        for sign, op in moves:
            child_x = 2 * x + sign * RADIUS
            a = product_sparse(op, poly)
            for sign2, op2 in moves:
                child_y = 2 * y + sign2 * RADIUS
                if child_x - child_y > 2 * RADIUS:
                    continue
                next_poly = list(zip(*product_sparse(op2, list(zip(*a)))))
                todo.append((next_poly, base << (2 * n), child_x, child_y, d * 2))
    return count


def two():
    data = integers("polynomials.json")
    for idx, r in enumerate(data):
        n = r["d"]
        co = r["coeff"]
        assert n == 7 and all(
            i >= 0 and j >= 0 and 1 <= i + j <= n and c > 0 for i, j, c in co
        )
        assert len({(i, j) for i, j, _ in co}) == len(co)
        assert sorted((j, i, v) for i, j, v in co) == sorted(map(tuple, co))
        assert 0 < r["C"] <= 10**8 and sum(c for i, j, c in co) < 99 * 10**19
        assert (
            exp_below(268 * 512, 1000) > SCALE * 10**11 * 100 * 512**n
            and 268 * 512 > n * 1000
        )
        # First evaluate P at the complete interpolation grid in the original variables.
        pts = [RADIUS * (2 * h - n) for h in range(n + 1)]
        values = [
            [
                r["C"] * 10**11 * n**n
                + sum(c * a**i * b**j * n ** (n - i - j) for i, j, c in co)
                for b in pts
            ]
            for a in pts
        ]
        transform, q = reconstruction(n, True)
        mat = apply_both(transform, values)
        den = 10**19 * n**n * q * q
        a, b, g = [r[z] for z in ("tilt", "beta", "g")]
        assert 0 < a < UNIT and 0 < b < UNIT and g > 0
        add = [(10, i, j) for i in (-268000, 268000) for j in (-268000, 268000)]
        checks = [[(PRICE, UNIT, a)] + add, [(g * UNIT, b, b)] + add]
        print("Two columns", idx, certify(mat, den, checks, True), flush=True)


def three(dim):
    r = integers("triples.json")[str(dim)]
    n = 9
    assert r["C"] > 0 and all(
        i >= 0 and j >= k >= 0 and 1 <= i + j + k <= n and w > 0
        for i, j, k, w in r["P"]
    )
    assert r["C"] + sum(w for i, j, k, w in r["P"]) < 4 * 10**20
    assert exp_below(100, 1) > 4 * 10**14 * SCALE * 500**n
    assert 0 <= r["sh"] <= 1000
    # Evaluate the unshifted coefficient array at a rational point.
    # Coordinates are scaled by q. Return an integer over 2*10^20*q^9.
    q = 1000 * n * n

    def evaluate(x, y, z):
        x -= r["sh"] * (q // 1000)
        a = [x**i for i in range(n + 1)]
        b = [y**i for i in range(n + 1)]
        c = [z**i for i in range(n + 1)]
        return 2 * r["C"] * q**n + sum(
            w * a[i] * (b[j] * c[k] + b[k] * c[j]) * q ** (n - i - j - k)
            for i, j, k, w in r["P"]
        )

    pts = [RADIUS * (2 * h - n) * 1000 * n for h in range(n + 1)]
    tx, coeff = reconstruction(n, False)
    den = 2 * 10**20 * q**n * coeff**3
    main = [
        (PRICE, UNIT, 2000 * r["theta"]),
        (1000 * r["lo"], -r["u"] * 1000, 0),
        (1000 * r["hi"], -r["u"] * 1000, 2000 * r["q"]),
    ]
    outputs = []
    # Run all 60 cases including both choices of the equivalent coordinates,
    # retaining exact repetitions to be checked just once.
    seen = set()
    for pivot in range(3):
        for part in (0, 1):
            values = []
            for h in range(n + 1):
                row = []
                for x in pts:
                    line = []
                    for average in pts:
                        other = x + ((h + part * n) * (average - x)) // n
                        last = 2 * average - other
                        point = [other, last]
                        point.insert(pivot, x)
                        line.append(evaluate(*point))
                    row.append(line)
                values.append([el for line in row for el in line])
            controls = products(tx, values)
            for arr in controls:
                key = tuple(arr)
                if key in seen:
                    continue
                seen.add(key)
                table = [arr[i * (n + 1) : (i + 1) * (n + 1)] for i in range(n + 1)]
                count = certify(apply_both(tx, table), den, [main], False)
                outputs.append(count)
    print(
        "Three columns",
        dim,
        "distinct polynomials",
        len(seen),
        "leaves",
        sum(outputs),
        flush=True,
    )


if __name__ == "__main__":
    two()
    for index in integers("triples.json"):
        three(int(index))
    print("Polynomial recount passed.")
