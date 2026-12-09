"""Finite supplement for four-relaxed-prefix.md. Python 3.10+, assertions enabled."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
from unittest.mock import patch


source = Path(__file__).resolve().parent.parent / "star"
sys.path.insert(0, str(source))
import check_interval as interval


def marked_prefix_mass(root, children):
    root_bit = 1 << root
    child_bits = sum(1 << i for i in children)

    def compute(weights, anchors, clashes, residual, table):
        depth = len(anchors)
        value = Fraction(0)
        for mask in range(1 << depth):
            if root < depth and mask & child_bits and not mask & root_bit:
                continue
            touched = blocked = weight = 0
            for j in range(depth):
                if mask & (1 << j):
                    if clashes[j] & mask:
                        break
                    touched |= anchors[j]
                    blocked |= residual[j]
                    weight += weights[j]
            else:
                value += Fraction(table[blocked], 1 << (weight + touched.bit_count()))
        return value

    return compute


def role_assignments(weights, fresh_anchors):
    for root, raw in enumerate(weights):
        if raw < 2 or fresh_anchors[root] != 0:
            continue
        eligible = [j for j, beta in enumerate(fresh_anchors) if j != root and beta <= 1]
        for count in (1, 2):
            for children in combinations(eligible, count):
                yield root, children


def certify():
    rows = spectra = traces_checked = marked_checked = 0
    for r in (0, *range(2, 32)):
        for c in range(27):
            if not interval.canonical_candidate(r, c):
                continue
            rows += 1
            traces, counts, tail, seed = interval.scalar_stage(r, c)
            spectra += counts["spectra"]
            if not traces:
                continue
            assert r <= 6
            tables = set(interval.residual_tables(r))
            for weights, fresh_anchors in traces:
                args = (r, c, weights, fresh_anchors, tables, tail, seed)
                interval.check_trace(*args)
                traces_checked += 1
                for root, children in role_assignments(weights, fresh_anchors):
                    with patch.object(interval, "prefix_mass", marked_prefix_mass(root, children)):
                        interval.check_trace(*args)
                    marked_checked += 1
    assert (rows, spectra, traces_checked, marked_checked) == (64, 392984, 27, 20)
    return rows, spectra, traces_checked, marked_checked


def check_projection():
    # Two graph edges (0,1) and (2,3); children 4,6 conflict only with
    # their respective exterior neighbor. Root 5 comes after child 4.
    weights = (0, 2, 1, 0, 1, 4, 3)
    graph_edges = ((0, 1), (2, 3), (0, 4), (2, 6))
    root, child = 1 << 5, (1 << 4) | (1 << 6)

    def valid(mask, available):
        conflict = any(mask & (1 << i) and mask & (1 << j) for i, j in graph_edges)
        return not conflict and not (available & root and mask & child and not mask & root)

    def mass(masks):
        return sum(Fraction(1, 1 << sum(w for i, w in enumerate(weights) if mask & (1 << i)))
                   for mask in masks)

    all_bits = (1 << len(weights)) - 1
    full = [mask for mask in range(all_bits + 1) if valid(mask, all_bits)]
    for available in range(all_bits + 1):
        projection = {mask & available for mask in full}
        relaxed = {mask for mask in range(all_bits + 1)
                   if not mask & ~available and valid(mask, available)}
        assert relaxed == projection
    left = 1 + Fraction(1, 1 << weights[0]) + Fraction(1, 1 << weights[1])
    right = 1 + Fraction(1, 1 << weights[2]) + Fraction(1, 1 << weights[3])
    left_del = 1 + Fraction(1, 1 << weights[1])
    right_del = 1 + Fraction(1, 1 << weights[3])
    x, c, y = (Fraction(1, 1 << w) for w in weights[4:])
    assert mass(full) == left * right + c * (left + x * left_del) * (right + y * right_del)
    # Introducing the root really can lower the relaxed mass.
    before, after = (1 << 5) - 1, (1 << 6) - 1
    assert mass({m & before for m in full}) > mass({m & after for m in full})


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_projection()
    print("Rows, scalar spectra, original exact traces, additional marked traces:", certify())
    print("Explicit ordinary-conflict projection checked on all 128 available sets.")
