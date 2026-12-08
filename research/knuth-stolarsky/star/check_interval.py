"""Exact finite part of the weighted interval graph proof (Python >=3.10).

Run `python check_interval.py` with assertions enabled. No dependencies.
The inequalities and the completeness of the enumeration are in proof.md.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod


def power(exponent):
    return Fraction(2) ** exponent


def bits_cap(integer):
    """Largest possible binary population of an integer at most integer."""
    return (integer + 1).bit_length() - 1


def packing_cap(r):
    if r % 2 == 0:
        return 3 ** (r // 2)
    assert r >= 3
    return 5 * 3 ** ((r - 3) // 2)


def canonical_candidate(r, C):
    H = packing_cap(r)
    allowance = power(r - C)
    if allowance >= bits_cap(H):
        return False
    product_bound = Fraction(H)
    previous_count = 0
    for grade in range(1, 49):
        factor = 6 if grade == 1 else 1 << (grade + 2)
        count = 0
        while allowance * (1 << count) < bits_cap(H * factor ** count):
            count += 1
        upper_count = count - 1
        assert upper_count >= previous_count
        product_bound *= (1 + power(-grade)) ** (upper_count - previous_count)
        previous_count = upper_count
    omitted_log_bound = Fraction(64, 1 << 48)
    return product_bound >= (1 << C) * (1 - omitted_log_bound)


def scalar_stage(r, C):
    target = 1 << C
    M = min(packing_cap(r), target - 1)
    allowance = power(r - C)
    log_upper = (M - 1).bit_length()

    @cache
    def rank(t):
        return max(1, int((allowance * (1 << t) - log_upper) // t) - 2)

    @cache
    def raw_product(weights):
        return prod(1 + power(-w) for w in weights)

    @cache
    def tail(q):
        # The tail starting at index 13 may be included even when q>=13.
        head = prod(1 + power(-max(8, rank(i))) for i in range(q + 1, 13))
        remaining_log_bound = power(1 - rank(13))
        assert remaining_log_bound < 1 and C - r <= 6
        return head / (1 - remaining_log_bound)

    @cache
    def conditional_cap(weights, touched):
        upper = M * (1 << touched) * prod((1 << w) + 1 for w in weights)
        return bits_cap(upper)

    def seed(exponent, t):
        return 6 <= exponent <= allowance * (1 << (t + 1))

    traces = []
    counts = Counter()
    q_max = next(t for t in range(1, 31) if rank(t) > 7) - 1
    for q in range(q_max + 1):
        for weights in combinations_with_replacement(range(1, 8), q):
            counts['spectra'] += 1
            if any(w < rank(i) for i, w in enumerate(weights, 1)):
                continue
            if M * raw_product(weights) * tail(q) < target:
                continue
            if any(conditional_cap(weights[:i], 2 * i) <= allowance * (1 << i)
                   for i in range(1, q + 1)):
                continue

            def visit(betas, mass_upper):
                t = len(betas)
                touched = sum(betas)
                exponent = C + sum(weights[:t]) + touched
                if t and conditional_cap(weights[:t], touched) <= allowance * (1 << t):
                    return
                if (t < q or q == 0) and seed(exponent, t):
                    return  # proper prefix; p>=1 covers q=0
                if t == q:
                    if seed(exponent, q):
                        # Propagation excludes p>q. Apply upper bounds for p=q.
                        if mass_upper < target:
                            return
                        max_excess = int((mass_upper - target) * (1 << (exponent - C)))
                        if 1 + bits_cap(max_excess) <= allowance * (1 << q):
                            return
                        if exponent - weights[-1] - betas[-1] <= allowance * (1 << q):
                            return
                    traces.append((weights, betas))
                    return
                # At least one light positive remains, so this prefix is proper.
                clipped = min(mass_upper, target - power(C - exponent))
                for new_anchors in range(3):
                    following = clipped * (1 + power(-weights[t] - new_anchors))
                    if following * raw_product(weights[t+1:]) * tail(q) >= target:
                        visit(betas + (new_anchors,), following)

            visit((), Fraction(M))
    return traces, counts, tail, seed


def residual_tables(r):
    """Every spanning K2/P3 arrangement, modulo an initial relabeling."""
    for triples in range(r // 3 + 1):
        if (r - 3 * triples) % 2:
            continue
        required = {(3*i, 3*i+1) for i in range(triples)}
        required |= {(3*i+1, 3*i+2) for i in range(triples)}
        required |= {(i, i+1) for i in range(3 * triples, r, 2)}
        free = sorted(set(combinations(range(r), 2)) - required)
        for pattern in range(1 << len(free)):
            adjacent = [0] * r
            for i, j in list(required) + [e for k, e in enumerate(free) if pattern & (1 << k)]:
                adjacent[i] |= 1 << j
                adjacent[j] |= 1 << i
            independent = [1] * (1 << r)
            for mask in range(1, 1 << r):
                bit = mask & -mask
                other = mask ^ bit
                independent[mask] = (independent[other]
                                     + independent[other & ~adjacent[bit.bit_length()-1]])
            # Lookup uses the deleted mask, the complement of the induced mask.
            yield tuple(reversed(independent))


def prefix_mass(weights, anchors, clashes, residual, table):
    numerator = Fraction(0)
    for mask in range(1 << len(anchors)):
        touched = blocked = weight = 0
        for j in range(len(anchors)):
            if mask & (1 << j):
                if clashes[j] & mask:
                    break
                touched |= anchors[j]
                blocked |= residual[j]
                weight += weights[j]
        else:
            numerator += Fraction(table[blocked], 1 << (weight + touched.bit_count()))
    return numerator


def check_trace(r, C, weights, betas, tables, tail, seed):
    target = 1 << C
    allowance = power(r - C)
    q = len(weights)
    suffix = [prod(1 + power(-w-b) for w, b in zip(weights[t:], betas[t:])) * tail(q)
              for t in range(q+1)]

    def visit(anchors, clashes, residual, actual):
        t = len(anchors)
        if actual >= target:
            if t == q:
                assert actual.numerator.bit_count() <= allowance * (1 << t), (
                    'endpoint', r, C, weights, betas, anchors, clashes, residual, actual)
            return  # any other positive contradicts essentiality
        exponent = C + sum(weights[:t]) + sum(betas[:t])
        if seed(exponent, t) or actual * suffix[t] < target:
            return
        assert t < q, ('open tail', r, C, weights, betas, anchors, clashes, residual, actual)
        old = sum(betas[:t])
        new = ((1 << betas[t]) - 1) << old
        for shared in range(1 << old):
            if shared.bit_count() + betas[t] > 2:
                continue
            for prior in range(1 << t):
                for extra in range(1 << r):
                    aa = anchors + (new | shared,)
                    cc = clashes + (prior,)
                    rr = residual + (extra,)
                    visit(aa, cc, rr, prefix_mass(weights, aa, cc, rr, table))

    for table in tables:
        if table[0] < target:
            visit((), (), (), Fraction(table[0]))


def main():
    if not __debug__:
        raise RuntimeError('Run this certificate with assertions enabled (omit -O).')
    assert 2**113 > 49**20 and 2**101 > 33**20
    pairs = [(r, C) for r in (0, *range(2, 32)) for C in range(27)
             if canonical_candidate(r, C)]
    assert len(pairs) == 64 and max(r for r, C in pairs) == 15 and max(C for r,C in pairs) == 13
    layouts = {}
    total = 0
    checked = 0
    for r, C in pairs:
        traces, counts, tail, seed = scalar_stage(r, C)
        total += counts['spectra']
        if traces:
            layouts[r, C] = len(traces)
            # A large table is never needed: a failure here is not a certificate.
            assert r <= 6, (r, C, 'unresolved scalar traces')
            tables = set(residual_tables(r))
            for weights, betas in traces:
                check_trace(r, C, weights, betas, tables, tail, seed)
                checked += 1
    assert (total, checked) == (392984, 27)
    print('Canonical pairs:', len(pairs))
    print('Sorted light spectra examined:', total)
    print('Scalar traces requiring exact layouts:', layouts)
    print('Verified traces:', checked, '; surviving endpoints or tails: 0')


if __name__ == '__main__':
    main()
