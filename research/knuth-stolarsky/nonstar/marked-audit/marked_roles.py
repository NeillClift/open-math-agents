"""Independent marked-role certificate, conditional on the 27 scalar traces.

Usage: python marked_roles.py
Uses the separate integer scalar replay. Imports no production verifier code.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from scalar_audit import possible_binade, scalar


def get_traces():
    count = 0
    for r in (0, *range(2, 32)):
        for c in range(27):
            if possible_binade(r, c):
                _, rows = scalar(r, c)
                for w, b in sorted(rows):
                    count += 1
                    yield r, c, w, b
    assert count == 27


def active_configurations(weights, fresh):
    # Partition positions by owner. Inactive roles/screens have identical
    # semantics to ordinary positions in every prefix of this light list.
    n = len(weights)
    @cache
    def rec(remaining):
        if not remaining:
            return ((),)
        first, *rest = remaining
        result = list(rec(tuple(rest)))
        for size in (2, 3):
            for others in combinations(rest, size - 1):
                block = (first, *others)
                free = tuple(p for p in rest if p not in block)
                for root in block:
                    if weights[root] < 2 or fresh[root] != 0:
                        continue
                    children = tuple(p for p in block if p != root)
                    if any(fresh[p] > 1 for p in children):
                        continue
                    result.extend((((root, children),) + suffix) for suffix in rec(free))
        return tuple(result)
    return rec(tuple(range(n)))


def seed(r, c, weights, fresh):
    exponent = c + sum(weights) + sum(fresh)
    return 6 <= exponent and (exponent << c) <= 1 << (1 + len(weights) + r)


def prove_marked_trace(r, c, weights, fresh, root, children):
    k = 1 << c
    if not seed(r, c, weights, fresh):
        if r == 0:
            assert c == 1 and weights[:2] == (1, 1) and fresh[:2] == (0, 0)
            assert root >= 2
            # The empty choice and both singletons survive on this prefix,
            # also if the two positives conflict or have absent prerequisites.
            assert 1 + sum(Fraction(1, 1 << w) for w in weights[:2]) >= k
            return 'proper prefix reaches K by its empty choice and two singletons'
        assert r == 2 and c == 2 and root == 1 and children == (0,)
        assert weights[0] == 1 and fresh[0] == 0
        # Residual K2 has three independent sets. The first child meets at
        # most one ordinary vertex in the WHOLE graph. Deleting that neighbor
        # from K2 leaves at least two independent sets.
        assert 3 + Fraction(2, 1 << weights[0]) >= k
        return 'proper child prefix reaches K on residual K2'

    if len(children) == 1:
        return 'second child heavy, so the full light list is a proper seed'

    # If any position is heavy, the full light list is a proper seed too.
    # In the remaining case the graph consists precisely of these positives
    # and the zeros. A second root would require three additional positives.
    ordinary = set(range(len(weights))) - {root, *children}
    assert r == 0 and c == 1 and len(ordinary) == 1
    (i,) = ordinary
    assert weights[i] == 3 and fresh[i] == 2
    assert fresh[root] == 0 and weights[root] >= 2
    # The single ordinary positive meets EXACTLY two anchors; two were fresh
    # and a positive cannot meet more than two. In anchor-normalized units its
    # independent-set sum without the three special positions is 1 + 1/32.
    base = 1 + Fraction(1, 1 << (weights[i] + 2))
    assert base + Fraction(k, 1 << weights[root]) < k
    return 'full endpoint mass below K by missing-root essentiality, else proper seed'


def main():
    closed = Counter()
    combinations_count = Counter()
    for r, c, weights, fresh in get_traces():
        for config in active_configurations(weights, fresh):
            combinations_count[len(config)] += 1
            if not config:
                continue
            assert len(config) == 1, (r, c, weights, fresh, config)
            closed[prove_marked_trace(r, c, weights, fresh, *config[0])] += 1
    assert combinations_count == {0: 27, 1: 20}, combinations_count
    print('Role partitions by active roots:', dict(combinations_count))
    for reason, count in sorted(closed.items()):
        print(f'{count:2d}  {reason}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    main()
