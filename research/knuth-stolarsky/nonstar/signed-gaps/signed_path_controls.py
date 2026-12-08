"""Independent literal controls for signed_path.py (Python 3.10+, stdlib)."""
from functools import cache
from itertools import product

import signed_path


@cache
def path_masks(f):
    return tuple(m for m in range(1 << f) if m & (m << 1) == 0)


def sums(word):
    values = [0]
    for value in word:
        values += [s + value for s in values]
    return values


def tight_control():
    previous = weights = None
    count = 0
    def check(word, negative, expected_n, expected_d, expected_groups):
        nonlocal previous, weights, count
        if word != previous:
            previous, weights = word, sums(word)
        f = len(word)
        big = sum(1 << j for j, x in enumerate(word) if x == 5)
        d = sum(word)
        dsmall = weights[((1 << f) - 1) ^ big]
        group = {}
        n = 0
        for choice in path_masks(f):
            penalty = choice ^ negative
            n += 1 << (d - weights[penalty])
            exponent = weights[penalty & ~big]
            maxexp, numerator = group.get(choice & big, (0, 0))
            group[choice & big] = max(maxexp, exponent), numerator + (1 << (dsmall - exponent))
        ub = 0
        for maxexp, numerator in group.values():
            denominator = 1 << (dsmall - maxexp)
            assert numerator % denominator == 0
            ub += (numerator // denominator + 1).bit_length() - 1
        assert n * (1 << expected_d) == expected_n * (1 << d)
        assert ub == expected_groups
        count += 1
    signed_path.run(check)
    print('Matched tight group and mass values by literal masks:', count)


def arbitrary_family_control():
    counts = []
    for f in range(1, 6):
        alphabet = (-3,-1,1,3) if f <= 4 else (-1,1)
        count = 0
        for g in product(alphabet, repeat=f):
            w = tuple(map(abs, g))
            weights = sums(w)
            neg = sum(1 << j for j, x in enumerate(g) if x < 0)
            d = sum(w)
            terms = [1 << (d - weights[m ^ neg]) for m in path_masks(f)]
            for n in sums(terms)[1:]:
                c = n.bit_length() - 1 - d
                assert n.bit_count() <= 1 << (f-c)
                count += 1
        counts.append(count)
    print('Literal arbitrary signed-word/subfamily pairs, f=1..5:', counts)


def chain_control():
    chain = (1,2,4,6,12,13,24,48,96,192,384,768,781,1562,3124,6248,12496,12509)
    for j,n in enumerate(chain[1:], 1):
        assert any(n-x in chain[:j] for x in chain[:j])
    g = (1,3,-6,4)
    p, q = (0,1,2,3), (0,0,1,2)
    def routes(i):
        if i == 0:
            return [0]
        return routes(p[i-1]) + [m | (1 << (i-1)) for m in routes(q[i-1])]
    F = routes(4)
    assert len(F) == len(set(F)) and set(F) <= set(path_masks(4))
    assert 4 in F
    totals = [7-sum(g[j] for j in range(4) if m >> j & 1) for m in F]
    assert sum(1 << t for t in totals) == chain[-1]
    assert max(totals) == 13
    print('12509 path expansion:', sorted(totals), 'binary weight:', chain[-1].bit_count())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    tight_control()
    arbitrary_family_control()
    chain_control()
