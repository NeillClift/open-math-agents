"""Independent integer replay of the scalar reductions in star/proof.md.

Supply the directory containing check_interval.py to compare complete trace sets.
Two different enumerations are used. The independent one grows sorted words of
arbitrary length while their initial segments pass the necessary tests, and
carries a numerator on the exact lattice instead of clipped rational masses.
"""

from fractions import Fraction
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path
import sys


def power_two(x):
    return Fraction(2) ** x


def packing(r):
    return (5 if r % 2 else 1) * 3 ** ((r - 3 * (r % 2)) // 2)


def max_ones(n):
    return (n + 1).bit_length() - 1


def possible_binade(r, c):
    a = power_two(r - c)
    h = packing(r)
    if max_ones(h) <= a:
        return False
    # Fill individual ranks with the first grade permitted for each one.
    grades = []
    for j in range(1, 49):
        multiplier = 6 if j == 1 else 2 ** (j + 2)
        k = len(grades) + 1
        while (a * 2**k) < max_ones(h * multiplier**k):
            grades.append(j)
            k += 1
    num, den_exp = h, 0
    for j in grades:
        num *= 2**j + 1
        den_exp += j
    return (num << 48) >= ((1 << 48) - 64) << (c + den_exp)


def scalar(r, c):
    a, threshold = power_two(r - c), 1 << c
    m = min(packing(r), threshold - 1)
    ell = (m - 1).bit_length()

    @cache
    def rank(i):
        return max(1, (a * 2**i - ell) // i - 2)

    first_heavy = next(i for i in range(1, 31) if rank(i) >= 8)
    n_spectra = sum(comb(q + 6, 6) for q in range(first_heavy))

    @cache
    def suffix(q):
        b = rank(13)
        assert b >= 2 and c - r <= 6
        # Bound exp(geometric sum) with the rational geometric series.
        cap = Fraction(1 << (b - 1), (1 << (b - 1)) - 1)
        for i in range(12, q, -1):
            cap *= 1 + Fraction(1, 1 << max(8, rank(i)))
        return cap

    answers = set()

    def fill_anchors(ws, products, sums, tail):
        q = len(ws)

        def advance(beta, d, num):
            t = len(beta)
            den_exp = d + sums[t]
            scaled_target = 1 << (den_exp + c)
            cap = a * 2**t
            exponent = den_exp + c
            if t and max_ones(m * products[t] << d) <= cap:
                return
            seed = 6 <= exponent <= 2 * cap
            if t == q:
                if num * tail < scaled_target:
                    return
                if seed:
                    if q == 0 or num < scaled_target:
                        return
                    if 1 + max_ones(num - scaled_target) <= cap:
                        return
                    if exponent - ws[-1] - beta[-1] <= cap:
                        return
                answers.add((ws, beta))
                return
            if seed:
                return
            clipped = min(num, scaled_target - 1)
            # A cheap admissible bound before selecting the next anchor count.
            if (num * products[q] * tail
                    < (scaled_target << (sums[q] - sums[t])) * products[t]):
                return
            for new in (0, 1, 2):
                advance(beta + (new,), d + new, clipped * ((1 << (ws[t] + new)) + 1))

        advance((), 0, m)

    def extend(ws, products, sums):
        q = len(ws)
        tail = suffix(q)
        if m * products[-1] * tail >= threshold << sums[-1]:
            fill_anchors(ws, products, sums, tail)
        if q + 1 >= first_heavy:
            return
        for w in range(max(rank(q + 1), ws[-1] if ws else 1), 8):
            new_product = products[-1] * ((1 << w) + 1)
            if max_ones((m * new_product) << (2 * (q + 1))) > a * 2**(q + 1):
                extend(ws + (w,), products + (new_product,), sums + (sums[-1] + w,))

    extend((), (1,), (0,))
    return n_spectra, answers


def compare(folder):
    spec = spec_from_file_location('original', Path(folder) / 'check_interval.py')
    original = module_from_spec(spec)
    spec.loader.exec_module(original)
    rows = spectra = traces = 0
    for r in [0] + list(range(2, 32)):
        for c in range(27):
            possible = possible_binade(r, c)
            assert possible == original.canonical_candidate(r, c), (r, c)
            if possible:
                rows += 1
                n_spectra, found = scalar(r, c)
                recorded, counts, _, _ = original.scalar_stage(r, c)
                assert found == set(recorded), (r, c, found ^ set(recorded))
                assert n_spectra == counts['spectra']
                spectra += n_spectra
                traces += len(found)
    print('Scalar rows, spectra and individual traces matched:', rows, spectra, traces)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    compare(sys.argv[1])
