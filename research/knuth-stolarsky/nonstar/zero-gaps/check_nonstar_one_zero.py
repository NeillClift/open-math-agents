"""Exact certificate for one zero anywhere in a nonconsecutive minor family.

Python 3.10+, no dependencies. All mass calculations use integer numerators.
The program should be run without -O. It verifies depths 1 through 95;
the accompanying proof covers all larger depths.
"""
from collections import Counter
from functools import cache
from math import factorial, prod


def population_cap(n):
    return (n + 1).bit_length() - 1


@cache
def endpoint_pairs(counts):
    """Maximal (mass of word, mass without last) at common scale 2^sum(weights)."""
    if not any(counts):
        return ((1, 1),)
    pairs = set()
    for w, n in enumerate(counts):
        if not n:
            continue
        other = counts[:w] + (n - 1,) + counts[w+1:]
        for a, b in endpoint_pairs(other):
            pairs.add(((a << w) + b, a << w))
    maximal = []
    for a, b in sorted(pairs, reverse=True):
        if not maximal or b > maximal[-1][1]:
            maximal.append((a, b))
    return tuple(maximal)


def group_cap(word, cutoff):
    heavy = sum(1 << i for i,w in enumerate(word) if w > cutoff)
    total = 0
    choose = heavy
    while True:
        if not (choose & (choose << 1)):
            blocked = heavy | (choose << 1) | (choose >> 1)
            a = prior = 1
            maximum = old_maximum = denominator = 0
            for i, w in enumerate(word):
                if (blocked >> i) & 1:
                    prior, old_maximum = a, maximum
                else:
                    a, prior = (a << w) + prior, a << w
                    maximum, old_maximum = max(maximum, old_maximum+w), maximum
                    denominator += w
            # Every permitted light subset has exponent at most maximum.
            unit = 1 << (denominator-maximum)
            assert a % unit == 0
            total += population_cap(a // unit)
        if choose == 0:
            break
        choose = (choose-1) & heavy
    return total


def run():
    totals = Counter()
    depth_counts = {}
    paths = [1,2]
    for f in range(2,96):
        paths.append(paths[-1]+paths[-2])
    for f in range(1,96):
        def raw(c):
            # Nonnegative binades only; if c<0, the trivial row count suffices.
            for j in range(c+1):
                least = max(1 << j, (2 << j)-2)
                if paths[f] > (1 << (f-j)) + least - 1:
                    return False
            return True

        max_c = endpoint_pairs((1,f-1))[0][0].bit_length() - 1 - (f-1)
        for heavy in range(f):
            positive_light = f-1-heavy
            den = positive_light + 5*heavy
            mass = 2*(3**positive_light)*(33**heavy)
            c = min(max_c, mass.bit_length()-1-den)
            if raw(c) or (1<<heavy)*population_cap(2*17**positive_light) <= 1<<(f-c):
                continue
            for x in range(positive_light+1):
                for y in range(positive_light-x+1):
                    for z in range(positive_light-x-y+1):
                        counts = (1,x,y,z,positive_light-x-y-z,heavy)
                        den = sum(w*n for w,n in enumerate(counts))
                        numerator = 1
                        left = f
                        upper = 1 << f
                        for w, n in enumerate(counts[:5]):
                            numerator *= ((1 << w)+1)**n
                            left -= n
                            upper = min(upper, (1 << left)*population_cap(numerator))
                        c = min(max_c, (numerator*33**heavy).bit_length()-1-den)
                        if raw(c) or upper <= 1<<(f-c):
                            continue
                        best = endpoint_pairs(counts)[0][0]
                        c = best.bit_length()-1-den
                        if raw(c) or upper <= 1<<(f-c):
                            continue
                        totals['profiles'] += 1
                        perms = factorial(f)//prod(factorial(n) for n in counts)
                        totals['represented_orders'] += perms
                        depth_counts[f] = depth_counts.get(f, 0)+1
                        word = []

                        def visit(a,b,left):
                            # Reversing a suffix turns its first site into the last.
                            # Full mass at scale 2^den is b*Y + (a-b)*Y_without_first.
                            peak = max(b*u+(a-b)*v for u,v in endpoint_pairs(left))
                            c = peak.bit_length()-1-den
                            if raw(c) or upper <= 1<<(f-c):
                                return
                            if len(word)==f:
                                totals['exact_orders'] += 1
                                assert any(group_cap(word,t) <= 1<<(f-c)
                                           for t in (4,3,2,1,0)), tuple(word)
                                return
                            for w,n in enumerate(left):
                                if not n:
                                    continue
                                other = left[:w]+(n-1,)+left[w+1:]
                                word.append(w)
                                visit((a<<w)+b,a<<w,other)
                                word.pop()
                        visit(1,1,counts)
    assert totals['profiles'] == 72 and totals['represented_orders'] == 20421351
    assert totals['exact_orders'] == 181927
    print(totals,depth_counts)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
