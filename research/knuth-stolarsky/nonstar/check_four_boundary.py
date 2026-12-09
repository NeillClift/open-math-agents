"""Finite controls for four-boundary-transfer.md; Python 3.10+, no packages."""

from fractions import Fraction
from itertools import product
from random import Random


def activity(weight):
    return Fraction(1, 1 << weight)


def intersects(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def conflict_edges(intervals):
    return [(i, j) for j, b in enumerate(intervals)
            for i, a in enumerate(intervals[:j]) if intersects(a, b)]


def assignments(weights, edges, root=None):
    rows = []
    denominator = 1 << sum(weights)
    for mask in range(1 << len(weights)):
        if any(mask >> i & mask >> j & 1 for i, j in edges):
            continue
        if root is not None and mask >> (root + 1) and not (mask >> root & 1):
            continue
        shift = sum(w for i, w in enumerate(weights) if mask >> i & 1)
        rows.append((mask, denominator >> shift))
    return rows, denominator


def mass(rows, forbidden=0, required=0):
    records, den = rows
    return Fraction(sum(w for mask, w in records if not mask & forbidden
                        and mask & required == required), den)


def interval_mass(intervals, forbidden=0):
    weights = [w for _, _, w in intervals]
    return mass(assignments(weights, conflict_edges(intervals)), forbidden)


def test_graphs():
    rng = Random(20261208)
    tests = incident_links = 0
    for le, ri in product((False, True), repeat=2):
        for q, e, d in ((2, 4, 5), (3, 5, 4), (4, 6, 7)):
            for _ in range(12):
                # Both ordinary boundary intervals are uniquely leftmost in
                # these representations (reflect either component as needed).
                def side(offset, exposed):
                    out = []
                    if exposed:
                        out.append((offset, offset + 4, rng.randrange(4)))
                    for j in range(rng.randrange(4)):
                        lo = rng.randrange(1, 7)
                        out.append((offset + lo, offset + lo + rng.randrange(4), rng.randrange(4)))
                    return out
                left, right = side(0, le), side(15, ri)
                base = left + right
                h = len(base)
                marked = (0 if le else None, len(left) if ri else None)
                def special_edge(k):
                    j = marked[k]
                    return [(j, h + 1 + k)] if j is not None else []
                edges = conflict_edges(base) + special_edge(0) + special_edge(1)
                weights = [w for _, _, w in base] + [q, e, d]
                full = assignments(weights, edges, h)
                a, a0 = interval_mass(left), interval_mass(left, int(le))
                b, b0 = interval_mass(right), interval_mass(right, int(ri))
                c, x, y = map(activity, (q, e, d))
                assert mass(full) == a * b + c * (a + x * a0) * (b + y * b0)

                for k, (own, available, other, other0, gamma, delta, has, other_has, offset) in enumerate((
                    (a, a0, b, b0, x, y, le, ri, 15),
                    (b, b0, a, a0, y, x, ri, le, 0),
                )):
                    child = 1 << (h + 1 + k)
                    excluded = mass(full, forbidden=child)
                    selected = mass(full, required=child) / (c * gamma)
                    assert selected == available * (other + delta * other0)
                    assert excluded == own * (other + c * (other + delta * other0))
                    assert excluded / selected <= 1 << (int(has) + 1)
                    mixed_weight = q + (d if k == 0 else e)
                    loc = offset if other_has else offset - 2
                    extra = [(loc - 2, loc - 2, q), (loc - 2, loc, mixed_weight)]
                    assert interval_mass(base + extra) == excluded
                # Selected ordinary v projects into its link. Deleting v's
                # entire neighborhood may delete a child but never its root.
                for v in range(h):
                    neighbors = {b if a == v else a for a, b in edges if v in (a, b)}
                    ordinary_delete = mass(full, forbidden=1 << v)
                    link = mass(full, required=1 << v) / activity(weights[v])
                    assert ordinary_delete <= (1 << len(neighbors)) * link
                    assert link == mass(full, forbidden=(1 << v) + sum(1 << j for j in neighbors))
                    incident_links += bool(neighbors.intersection((h + 1, h + 2)))
                tests += 1
    assert incident_links > 0
    return tests, incident_links


def interval_data(parents):
    marks = [0]
    arcs = []
    for i, j in enumerate(parents, 1):
        marks.append(marks[-1] + (j == i - 1))
        if j != i - 1:
            arcs.append((j + 1, i, marks[i] - marks[max(j, 0)]))
    return marks[-1], arcs


def run(start, other, parents):
    values = [start]
    for j in parents:
        values.append(values[-1] + (other if j == -1 else values[j]))
    return values[-1]


def test_suffixes():
    tests = 0
    for initial in ([0, 0, 1], [0, 0, 2, 1], [0, 1, 0, 3, 2]):
        u = run(1, 0, initial)
        for extra in ([], [0]):
            left = initial + extra
            big_u = run(1, 0, left)
            d0, left_arcs = interval_data(left)
            a = interval_mass(left_arcs)
            a0 = interval_mass(left_arcs, (1 << (len(left_arcs)-1)) if extra else 0)
            assert (1 << d0) * a == big_u and (1 << d0) * a0 == u
            for q, e, d in ((2, 5, 4), (3, 5, 6), (4, 6, 5)):
                c, x, y = map(activity, (q, e, d))
                p = big_u << e
                bval = p + u
                xval = ((p << q) + bval) << d
                v = xval + bval
                for suffix in product((-1, 0), range(2), range(3), range(4)):
                    dr, arcs = interval_data(suffix)
                    b = interval_mass(arcs)
                    b0 = interval_mass(arcs, int(suffix[0] == -1))
                    f = run(1, 0, suffix)
                    hh = run(0, 1, suffix)
                    assert ((1 << dr)*b, (1 << dr)*b0) == (f+hh, f)
                    n = run(v, xval, suffix)
                    assert n == f*v + hh*xval
                    pnorm = a*b + c*(a+x*a0)*(b+y*b0)
                    assert n == (1 << (d0+dr+q+e+d)) * pnorm
                    length = len(left) + e+q+d+3 + len(suffix)
                    assert length == d0+dr+q+e+d+len(arcs)+len(left_arcs)+3
                    assert n.bit_count() <= 1 << (length - (n.bit_length()-1))
                    tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    graphs, incident = test_graphs()
    print(f"Passed {graphs} graph controls including {incident} child-neighbor links.")
    print(f"Passed {test_suffixes()} parent-labelled endpoint and budget controls.")
