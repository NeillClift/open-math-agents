"""Exact checks for the series product theorem. Run next to check_four_relaxed.py,
or give its directory as the single command-line argument. Python 3.10+.
"""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys
from unittest.mock import patch

base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from check_four_relaxed import interval, marked_prefix_mass, role_assignments
from check_spines import generated


def verify_traces():
    pairs = spectra = layouts = active_one = active_two = 0
    for r in (0, *range(2, 32)):
        for c in range(27):
            if not interval.canonical_candidate(r, c):
                continue
            pairs += 1
            traces, counts, tail, seed = interval.scalar_stage(r, c)
            spectra += counts["spectra"]
            if not traces:
                continue
            assert r <= 6
            tables = set(interval.residual_tables(r))
            for weights, betas in traces:
                args = (r, c, weights, betas, tables, tail, seed)
                interval.check_trace(*args)
                layouts += 1
                marked = list(role_assignments(weights, betas))
                masks = []
                for root, children in marked:
                    masks.append(sum(1 << j for j in (root, *children)))
                    with patch.object(interval, "prefix_mass", marked_prefix_mass(root, children)):
                        interval.check_trace(*args)
                    active_one += 1
                active_two += sum(a & b == 0 for a, b in combinations(masks, 2))
    assert (pairs, spectra, layouts, active_one, active_two) == (64, 392984, 27, 20, 0)
    return pairs, spectra, layouts, active_one, active_two


def check_expansion():
    # A small exact algebra check with a mixture of empty and occupied ports.
    systems = []
    for weights in ((0, 1, 2, 1), (2, 0, 1, 3), (0, 0, 2, 4)):
        v, w, e, d = (Fraction(1, 1 << s) for s in weights)
        a = (1+v)*(1+w)
        j = (1+v+e)*(1+w+d)
        c = Fraction(1, 4)
        systems.append((a, j, c, a+c*j))
    for r in range(1, 4):
        for chosen in combinations(range(3), r):
            upper = total = Fraction(1)
            for i, (a, j, c, f) in enumerate(systems):
                upper *= j if i in chosen else f
                total *= f
            exact = 0
            for flags in product((False, True), repeat=r):
                s = sum(flags)
                term = coefficient = Fraction(1)
                for i, (a, j, c, f) in enumerate(systems):
                    if i not in chosen:
                        term *= f
                    elif flags[chosen.index(i)]:
                        coefficient *= c
                        term *= j
                    else:
                        term *= a
                assert term*4**(r-s) >= upper
                exact += coefficient*term
            assert exact == total


def core(e, q, d):
    assert e >= 1 and q >= 2 and d >= 1
    ops = [()]
    def append(i, j):
        ops.append((i, j))
        return len(ops)-1
    def doubles(i, count):
        for _ in range(count):
            i = append(i, i)
        return i
    p = doubles(0, e)
    b = append(p, 0)
    z = doubles(p, q)
    t = append(z, b)
    x = doubles(t, d)
    append(x, b)
    return ops


def values(ops):
    result = [1]
    for i, j in ops[1:]:
        result.append(result[i]+result[j])
        assert result[-1] > result[-2]
    return result


def serial(left, right):
    k = len(left)-1
    return left+[(i+k, j+k) for i, j in right[1:]]


def check_chains():
    count = 0
    for a, b in product(product(range(1, 4), range(2, 5), range(1, 4)), repeat=2):
        left, right = core(*a), core(*b)
        ops = serial(left, right)
        chain = values(ops)
        sites = [i for i, p in enumerate(ops[1:], 1) if i-1 not in p]
        assert len(sites) == 2 and all(sum(j < t <= i for i, p in enumerate(ops) for j in p if j < i-1) == 4 for t in sites)
        assert chain[-1] == values(left)[-1]*values(right)[-1]
        n = chain[-1]
        assert n.bit_count() <= 1 << (len(ops)-n.bit_length())
        count += 1
    ops = core(2, 2, 1)
    pair = values(serial(ops, ops))
    assert pair == [1, 2, 4, 5, 8, 16, 21, 42, 47, 94, 188, 235, 376, 752, 987, 1974, 2209]
    assert 2*(47).bit_length()-2 < (2209).bit_length()-1
    return count


def count_small_graphs(length):
    total = serial_count = shared_count = overlaid = width_four_shared = 0
    for _, ops in generated(length):
        sites = [i for i, parents in enumerate(ops[1:], 1) if i-1 not in parents]
        if len(sites) != 2:
            continue
        t, u = sites
        cut = any(all(j >= v for parents in ops[v+1:] for j in parents)
                  for v in range(t, u))
        bridges = [(i, j) for i in range(u, len(ops)) for j in ops[i] if j < t]
        assert not (cut and bridges)
        total += 1
        serial_count += cut
        shared_count += bool(bridges)
        overlaid += not bridges and not cut
        width = max(sum(j < v for parents in ops[v:] for j in parents)
                    for v in range(1, len(ops)))
        assert width >= 4
        if bridges and width == 4:
            assert all(i == u and j == t-1 for i, j in bridges)
            width_four_shared += 1
    assert total == serial_count+shared_count+overlaid
    return total, serial_count, shared_count, overlaid, width_four_shared


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_expansion()
    print("Two-hole parent-labelled products:", check_chains())
    for length in (7, 8):
        print("Live two-site DAGs, serial, shared, neither, width-four shared at",
              length, ":", count_small_graphs(length))
    print("Rows, spectra, ordinary traces, one active role, disjoint pairs:",
          verify_traces())
