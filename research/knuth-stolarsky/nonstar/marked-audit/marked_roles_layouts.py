"""Second implementation of exact light-layout verification, on a broader
family of residual graphs. Usage: python marked_roles_layouts.py

The inputs are the 27 survivors of the independent scalar replay. Residual graphs are obtained
from all labelled adjacency patterns up to nondecreasing degree. We require
only no isolated vertex and the independent-set cap for its size. No spanning
factor enumeration. Prefix masses are computed by integer counts of independent
sets and inclusion of every valid subset, with an explicit common denominator.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

from marked_roles import active_configurations, get_traces, seed


def packing(r):
    if not r % 2:
        return 3 ** (r // 2)
    return 5 * 3 ** ((r - 3) // 2)


@cache
def residuals(r):
    pairs = tuple(combinations(range(r), 2))
    results = set()
    for edge_pattern in range(1 << len(pairs)):
        edges = []
        degrees = [0] * r
        for j, (x, y) in enumerate(pairs):
            if edge_pattern & (1 << j):
                edges.append(1 << x | 1 << y)
                degrees[x] += 1
                degrees[y] += 1
        if r and (degrees != sorted(degrees) or not degrees[0]):
            continue
        independent = [s for s in range(1 << r) if all(s & e != e for e in edges)]
        if len(independent) > packing(r):
            continue
        results.add(tuple(sum(s & deleted == 0 for s in independent)
                          for deleted in range(1 << r)))
    return sorted(results)


def heavy_factor(r, c, q):
    m = min(packing(r), (1 << c) - 1)
    allowance = Fraction(2) ** (r-c)
    ell = (m - 1).bit_length()
    def rank(t):
        return max(1, (allowance * 2 ** t - ell) // t - 2)
    return prod(1 + Fraction(1, 1 << max(8, rank(i))) for i in range(q+1, 13)) / (
        1 - Fraction(1, 1 << (rank(13)-1)))


def verify(r, c, weights, fresh, config, counts):
    q = len(weights)
    k = 1 << c
    allowance = Fraction(2) ** (r - c)
    remainder = [heavy_factor(r, c, q)] * (q+1)
    for i in reversed(range(q)):
        remainder[i] = remainder[i+1] * (1 + Fraction(1, 1 << (weights[i] + fresh[i])))

    # Each live positive subset is (binary selection, anchor union, residual
    # union, sum of selected weights). Appending a positive never needs to
    # rebuild the independent sets of its whole prefix. Prerequisites are
    # imposed only at measurement, since adding a root changes admissibility.
    def visit(table, i, subsets):
        exponent = sum(weights[:i]) + sum(fresh[:i])
        denominator = 1 << exponent
        numerator = 0
        for selection, anchors, excluded, raw_sum in subsets:
            if any(root < i and not (selection & (1 << root)) and
                   any(selection & (1 << child) for child in children)
                   for root, children in config):
                continue
            numerator += table[excluded] << (exponent - raw_sum - anchors.bit_count())
        counts['visited'] += 1
        if numerator >= k * denominator:
            if i == q:
                assert numerator.bit_count() <= allowance * (1 << i)
                counts['full endpoint'] += 1
            else:
                counts['proper >= K'] += 1
            return
        if seed(r, c, weights[:i], fresh[:i]):
            counts['seed'] += 1
            return
        upper = remainder[i]
        if numerator * upper.numerator < k * denominator * upper.denominator:
            counts['suffix'] += 1
            return
        assert i < q, (r, c, weights, fresh, config)
        seen = sum(fresh[:i])
        new_anchor_bits = ((1 << fresh[i]) - 1) << seen
        for reused_count in range(min(seen, 2 - fresh[i]) + 1):
            for reused in combinations(range(seen), reused_count):
                anchor_bits = new_anchor_bits | sum(1 << j for j in reused)
                for conflicts, excluded in product(range(1 << i), range(1 << r)):
                    extensions = [(s | 1 << i, anchors | anchor_bits, blocked | excluded, raw + weights[i])
                                  for s, anchors, blocked, raw in subsets if s & conflicts == 0]
                    visit(table, i+1, subsets + extensions)

    for table in residuals(r):
        if table[0] < k:
            visit(table, 0, [(0, 0, 0, 0)])


def main():
    counts = Counter()
    for r, c, weights, fresh in get_traces():
        for config in active_configurations(weights, fresh):
            verify(r, c, weights, fresh, config, counts)
    print('Exact layout counts', dict(counts))
    print('Different residual tables by size',
          {r: len(residuals(r)) for r in (0, 2, 3, 4, 5, 6)})


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    main()
