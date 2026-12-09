"""Replay the one mandatory site, five crossing arcs proof on live fixed DAGs."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys


def holes(ops):
    return [i for i in range(1, len(ops)) if i - 1 not in ops[i]]


def jumps(ops):
    D = [0]
    arcs = []
    for i, parents in enumerate(ops[1:], 1):
        D.append(D[-1] + (parents[0] == parents[1] == i - 1))
        for j in parents:
            if j < i - 1:
                arcs.append((j, i, D[i] - D[j]))
    return D, arcs


def mass(arcs, length):
    # Integer-scaled recurrence. The denominator need only cover an entire
    # independent set; the sum of all nonnegative weights always suffices.
    scale = sum(w for _, _, w in arcs)
    by_end = [[] for _ in range(length + 1)]
    for j, i, w in arcs:
        by_end[i].append((j, w))
    table = [1 << scale]
    for row in by_end[1:]:
        table.append(table[-1] + sum(table[j] >> w for j, w in row))
    return Fraction(table[-1], 1 << scale)


def binade(x):
    g = x.numerator.bit_length() - x.denominator.bit_length()
    return g - (x < power(g))


def power(k):
    return Fraction(1 << k) if k >= 0 else Fraction(1, 1 << -k)


def exchange(v, ops, t, later):
    # The top b has exactly one later use. At k=4 this can be the first
    # or second later arc. At k=5 the nonnested case puts it last.
    b = t - 1
    (r,) = (e[1] for e in later if e[0] == b)
    assert ops[b].count(b - 1) == 1
    side = next(i for i in ops[b] if i != b - 1)
    assert side < max(ops[t])
    assert set(ops[r]) == {r - 1, b}
    new = [()]
    values = [1]
    ix = {0: 0}

    def put(left, right):
        new.append((left, right))
        values.append(values[left] + values[right])
        assert values[-1] > values[-2]
        return len(values) - 1

    for i in range(1, len(ops)):
        if i == b:
            continue
        if i == r:
            mid = put(ix[r - 1], ix[b - 1])
            ix[i] = put(mid, ix[side])
        else:
            ix[i] = put(*(ix[j] for j in ops[i]))
        assert values[ix[i]] == v[i]
    assert len(values) == len(v) and values[-1] == v[-1]
    new_holes = holes(new)
    if not new_holes:
        return "exchange to star"
    assert new_holes == [ix[t]]
    _, arcs = jumps(new)
    new_k = sum(j < ix[t] <= i for j, i, _ in arcs)
    assert new_k == len(later) + 3
    return {5: "exchange to five", 6: "exchange to six"}[new_k]


def decide(v, ops, t, D, X, H, diagnostics):
    length = len(ops) - 1
    h = len(H)
    f = length - D[-1]
    assert h + 4 == f
    A = mass(H, length)
    B = Fraction(v[-1], 1 << D[-1])
    g = binade(A)
    delta = binade(B) - g
    assert delta <= 3
    # Each list entry is a labelled arc occurrence. Equal parents at t
    # contribute twice, even when both its interval and its weight coincide.
    links = []
    terms = []
    for j, i, w in X:
        graph = [e for e in H if e[1] <= j or i <= e[0]]
        P = mass(graph, length)
        links.append(graph)
        terms.append(P / (1 << w))
        assert power(len(graph) - binade(P)) <= power(h - g)
    assert sum(terms) == B
    M = sum(term for arc, term in zip(X, terms) if arc[1] == t)
    assert M == A * v[t] / v[t - 1]
    m = t - 1 - max(ops[t])
    U = power(h - g)
    initial_cost = power(h + 1 - m - binade(M))
    assert initial_cost <= U
    budget = power(f - binade(B))

    later_idx = [i for i, arc in enumerate(X) if arc[1] > t]
    later = [X[i] for i in later_idx]
    assert len(later) == 3
    nested = []
    for x, y in combinations(later_idx, 2):
        # x begins its backwards jump earlier in chronological source order.
        if X[y][0] <= X[x][0]:
            nested.append((x, y))  # x is the inner arc
    if not nested:
        diagnostics[exchange(v, ops, t, later)] += 1

    if delta <= 2:
        assert initial_cost + 3 * U <= budget
        return "lower binade"
    assert delta == 3 and budget == 2 * U and initial_cost <= U / 2
    assert sum(z <= power(g) for z in terms) <= 1
    for i, arc in enumerate(X):
        if arc[2] == 0 and links[i] == H:
            model = H + X[:i] + X[i + 1:]
            assert len(model) == f and mass(model, length) == B
            return "default zero"
    if not nested:
        return "hard " + exchange(v, ops, t, later)

    # Every nested pair suffices. Verify every eligible pair separately.
    for x, y in nested:
        j, i, w = X[y]
        inner_w = X[x][2]
        assert inner_w <= w and terms[x] >= terms[y]
        model = links[x] + [(j, i, w - inner_w)]
        P = mass(model, length)
        assert P / (1 << inner_w) == terms[x] + terms[y]
        assert terms[x] > power(g) and inner_w == 0
        assert len(links[x]) < h
        left = next(z for z in later_idx if z not in (x, y))
        other_cost = power(len(links[left]) - binade(mass(links[left], length)))
        assert initial_cost + power(len(model) - binade(P)) + other_cost <= budget
    return "nested pair"


def named_controls():
    # The last chord is deliberately light but nonzero. It prevents the
    # crossing to b from leaving a full graph. Its source is the first
    # crossing above t, so it survives the earlier of the two nested arcs.
    small = [(1, 1), (2, 2), (4, 1), (5, 1), (6, 1)]
    large = [(1, 1), (2, 2), (4, 4), (8, 4), (12, 1), (13, 1), (14, 1)]
    cases = [
        (small, 6, (5, 6, 7), 3, "hard exchange to star"),
        (large, 13, (13, 14, 15), 4, "hard exchange to six"),
        (large, 13, (14, 13, 15), 4, "nested pair"),
        (large, 13, (14, 8, 15), 4, "nested pair"),
    ]
    for prefix, p, parents, doubles, expected in cases:
        operations = prefix + [(p, p)]
        top = 2 * p
        first = top + parents[0]
        for old in parents:
            operations.append((top, old))
            top += old
        for _ in range(doubles):
            operations.append((top, top))
            top *= 2
        operations.append((top, first))
        v, ops = [1], [()]
        for a, b in operations:
            ops.append((v.index(a), v.index(b)))
            v.append(a + b)
            assert v[-1] > v[-2]
        t, = holes(ops)
        D, arcs = jumps(ops)
        X = [e for e in arcs if e[0] < t <= e[1]]
        H = [e for e in arcs if not e[0] < t <= e[1]]
        assert len(X) == 5
        why = decide(v, ops, t, D, X, H, Counter())
        assert why == expected
        print("target", v[-1], why, "chain", *v)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--support", type=Path, default=Path(__file__).resolve().parent,
                    help="Directory containing the published check_spines.py")
    ap.add_argument("--depth", type=int, default=8)
    args = ap.parse_args()
    named_controls()
    sys.path.insert(0, str(args.support))
    from check_spines import generated
    decisions, diagnostics, four = Counter(), Counter(), Counter()
    examples = {}
    for v, ops in generated(args.depth):
        missing = holes(ops)
        if len(missing) != 1:
            continue
        t = missing[0]
        D, arcs = jumps(ops)
        X = [e for e in arcs if e[0] < t <= e[1]]
        if len(X) == 4:
            later = [e for e in X if e[1] > t]
            uses = [i for i, e in enumerate(later) if e[0] == t - 1]
            assert len(later) == 2 and len(uses) in (1, 2)
            if len(uses) == 1:
                position = ("first use", "second use")[uses[0]]
                four[(position, exchange(v, ops, t, later))] += 1
            else:
                four["two top uses"] += 1
        if len(X) != 5:
            continue
        H = [e for e in arcs if not e[0] < t <= e[1]]
        why = decide(v, ops, t, D, X, H, diagnostics)
        decisions[why] += 1
        if why not in examples:
            examples[why] = (v, ops)
    print("length", args.depth, "graphs", sum(decisions.values()), dict(decisions))
    print("separate nonnested exchange controls", dict(diagnostics))
    print("four crossings, single-top exchanges and residual", dict(four))
    for why, ex in examples.items():
        print(why, *ex)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for this checker.")
    main()
