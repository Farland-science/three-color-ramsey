"""Check displayed examples and one cycle from the two three-color certificates.

Only exact integers and rationals are used. This check reconciles tables.
It does not replace either the mathematical proof or Lean.
"""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import json
import re

BASE = Path(__file__).resolve().parent
DEN = 10**14
ORDERS = (
    ((1, 1, 1), 0, 0, None),
    ((4, 1, 1), 894, 173, '1.192'),
    ((2, 1, 1), 1038, 264, '1.917'),
    ((4, 4, 1), 12181, 1369, '1.929'),
    ((2, 2, 1), 12233, 1410, '2.395'),
)


def decimal(x):
    whole, tail = divmod(x.numerator * 10**16, x.denominator)
    assert tail == 0
    a, b = divmod(whole, 10**16)
    return f'{a}.{b:016d}'.rstrip('0').rstrip('.')


def submitter_table():
    # The highlighted triples in the Lean statements are the quantities
    # checked here, independently of the storage order in AffineBook.lean.
    s = (BASE / 'lean' / 'AffineStatement.lean').read_text(encoding='utf-8')
    s = s.split('def pricesOfOrders', 1)[1].split('def FivePlaneClaim', 1)[0]
    return [tuple(map(int, t)) for t in re.findall(
        r'!\[\s*(\d+),\s*(\d+),\s*(\d+)\]', s)]


def compact_rows():
    # Reconstruct a sorted list by validating the binary tree's branch indices.
    src = (BASE / 'lean' / 'AffineBook.lean').read_text(encoding='utf-8')
    blocks = {}
    parts = re.split(r'private def (book\w+) : BookTree :=', src)
    for name, body in zip(parts[1::2], parts[2::2]):
        body = body.split('/--', 1)[0].strip()
        tokens = iter(re.findall(r'book[A-Za-z0-9]+|\d+|rfl', body))

        def parse():
            tag = next(tokens)
            if tag == 'bookLeaf':
                row = tuple(int(next(tokens)) for _ in range(3))
                assert next(tokens) == 'rfl'
                return row
            if tag == 'bookBranch':
                k = int(next(tokens))
                return k, parse(), parse()
            return blocks[tag]

        blocks[name] = parse()
        assert next(tokens, None) is None

    def visit(node, a, b):
        if all(type(n) is int for n in node):
            assert b == a + 1
            yield node
        else:
            p, left, right = node
            assert a < p < b
            yield from visit(left, a, p)
            yield from visit(right, p, b)

    return list(visit(blocks['bookRoot'], 0, 1414))


def min_cost(orders, table):
    # Each price is per unit of the largest order.
    return min((F(sum(a*b for a,b in zip(row, perm)), DEN*max(orders)), i)
               for i,row in enumerate(table) for perm in permutations(orders))


def cycle(w):
    red = w['one'][996]
    assert red[4] == [[0,DEN]]
    print('Reference cycle (article rows)')
    for row, target, arity, expected in [(0,12206,3,217710636359606),
                                          (12206,997,2,191418499801937)]:
        node = w['three'] if not row else w['two'][row-1-len(w['one'])]

        def edges(tree):
            if len(tree) == (4 if arity == 3 else 2):
                for child in tree[-2:]:
                    yield from edges(child)
            else:
                assert len(tree) == 2+arity
                for refs in tree[2:]:
                    for j, mass in refs:
                        yield j//6, mass

        weights = [m for j,m in edges(node) if j == target]
        assert weights == [expected]
        print(row, 'uses', target, 'with weight', decimal(F(expected,DEN)))
    assert red[0] == 324776985853410
    print('997 uses 0 with weight', decimal(F(red[0],DEN)))


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required. Omit -O.')
    paper = json.loads((BASE/'check'/'witness.json').read_text(encoding='utf-8'))
    long = paper['planes']
    short = compact_rows()
    highlighted = submitter_table()
    assert (len(long), len(short), len(highlighted)) == (12236,1414,5)
    print('Orders | article row, coefficient | compact row, coefficient | compact implies printed bound')
    for j,(orders,i,k,cap) in enumerate(ORDERS):
        assert short[k] == highlighted[j]
        x,m = min_cost(orders,long)
        y,n = min_cost(orders,short)
        assert (m,n) == (i,k)
        if cap:
            assert x < F(cap)
            assert (y < F(cap)) == (j in (2,4))
        else:
            assert x == y == 3*F('0.97706') == F('2.93118')
        print(orders, '|', i, decimal(x), '|', k, decimal(y), '|',
              'yes' if not cap or y < F(cap) else 'no')
    cycle(paper)
    print('PASS')


if __name__ == '__main__':
    main()
