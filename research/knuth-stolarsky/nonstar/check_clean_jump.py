"""Checks the clean-jump reduction for positive, parent-labelled addition chains."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement
import random


@dataclass(frozen=True)
class Arc:
    left: int
    right: int
    weight: int

    def meets(self, other):
        return max(self.left, other.left) < min(self.right, other.right)


def graph(ops, weighted):
    holes = {i for i, parents in enumerate(ops[1:], 1) if i - 1 not in parents}
    marks = [0]
    arcs = []
    for i, parents in enumerate(ops[1:], 1):
        marked = weighted and parents == (i - 1, i - 1)
        marks.append(marks[-1] + int(marked))
        if marked:
            continue
        jump_parents = list(parents)
        if i not in holes:
            jump_parents.remove(i - 1)
        arcs.extend(Arc(j, i, marks[i] - marks[j]) for j in jump_parents)
    protected = {e for e, arc in enumerate(arcs)
                 if any(arc.left < h <= arc.right for h in holes)}
    return arcs, protected, holes


def values_after(ops, suppressed):
    values = [1]
    for i, (j, k) in enumerate(ops[1:], 1):
        if i in suppressed:
            assert i - 1 in (j, k)
            values.append(values[-1])
        else:
            values.append(values[j] + values[k])
    return values


def check_construction(ops, suppressed):
    values = values_after(ops, suppressed)
    endpoint = values[-1]
    sequence = sorted({v for v in values if v <= endpoint})
    assert sequence[0] == 1 and len(sequence) - 1 <= len(ops) - 1 - len(suppressed)
    known = set()
    for v in sequence:
        if v > 1:
            j, k = ops[values.index(v)]
            assert values[j] in known and values[k] in known and values[j] + values[k] == v
        known.add(v)
    return endpoint


def direct_path_sum(ops, arcs, holes, forbidden):
    """Original path count when specific parent occurrences are unavailable."""
    by_source = [[] for _ in ops]
    for e, arc in enumerate(arcs):
        by_source[arc.right].append((e, arc.left))
    total = [1]
    for i in range(1, len(ops)):
        if not by_source[i]:
            total.append(2 * total[-1])  # Physical chronological doubling.
        else:
            major = 0 if i in holes else total[-1]
            total.append(major + sum(total[j] for e, j in by_source[i] if e not in forbidden))
    return total[-1]


def check(ops, counts):
    n = values_after(ops, set())[-1]
    L = len(ops) - 1
    checked = {}
    for weighted in (True, False):
        arcs, protected, holes = graph(ops, weighted)
        assert direct_path_sum(ops, arcs, holes, set()) == n
        mode = "weighted" if weighted else "unweighted"
        for e, arc in enumerate(arcs):
            if e in protected:
                continue
            neighbors = {j for j, other in enumerate(arcs) if j != e and arc.meets(other)}
            if neighbors & protected:
                continue
            forbidden = neighbors | {e}
            suppressed = {arcs[j].right for j in forbidden}
            q = len(neighbors)
            assert len(suppressed) == q + 1
            n0 = check_construction(ops, {arc.right})
            z = check_construction(ops, suppressed)
            assert n0 == direct_path_sum(ops, arcs, holes, {e})
            assert z == direct_path_sum(ops, arcs, holes, forbidden)
            assert z == (n - n0) << arc.weight
            assert 0 < z <= n0 <= z << q and n0 < n
            k = n.bit_length() - 1
            counts[mode, min(len(holes), 2)] += 1
            if n0 >= 1 << k:
                assert z.bit_length() - 1 >= k - q
                assert L - 1 - q - (z.bit_length() - 1) <= L - 1 - k
                # These small endpoints directly obey the induction hypotheses.
                assert n0.bit_count() <= 1 << (L - 1 - (n0.bit_length() - 1))
                assert z.bit_count() <= 1 << (L - 1 - q - (z.bit_length() - 1))
                assert n.bit_count() <= 1 << (L - k)
            checked[weighted, arc.right] = (q, arc.weight, n0, z)
    return checked


def generated(length):
    def visit(values, ops):
        if len(values) == length + 1:
            ancestors = {length}
            for i in range(length, 0, -1):
                if i in ancestors:
                    ancestors.update(ops[i])
            if len(ancestors) == length + 1:
                yield ops
            return
        for j, k in combinations_with_replacement(range(len(values)), 2):
            v = values[j] + values[k]
            if v > values[-1]:
                yield from visit(values + (v,), ops + ((j, k),))
    yield from visit((1,), ((),))


def random_chain(rng, length):
    values, ops = [1], [()]
    for i in range(1, length + 1):
        choices = [(j, k) for j, k in combinations_with_replacement(range(i), 2)
                   if values[j] + values[k] > values[-1]]
        parents = rng.choice(choices)
        ops.append(parents)
        values.append(sum(values[j] for j in parents))
    return ops


def controls():
    valid = ((), (0, 0), (1, 0), (1, 1), (3, 2), (4, 4), (5, 4),
             (5, 5), (7, 6), (8, 8), (9, 8), (10, 10), (11, 8))
    assert values_after(valid, set()) == [1, 2, 3, 4, 7, 14, 21, 28, 49, 98, 147, 294, 343]
    rows = check(valid, Counter())
    assert rows[True, 12] == (1, 2, 294, 196)
    assert rows[False, 12] == (3, 0, 294, 49)

    boundary = ((), (0, 0), (1, 0), (1, 1), (3, 3), (4, 4), (5, 2))
    assert values_after(boundary, set()) == [1, 2, 3, 4, 8, 16, 19]
    for weighted, expected in [(True, (2, 1, 18, 2)), (False, (3, 0, 18, 1))]:
        arcs, protected, holes = graph(boundary, weighted)
        e = next(i for i, a in enumerate(arcs) if a.right == 2)
        neighbors = {i for i, a in enumerate(arcs) if i != e and a.meets(arcs[e])}
        assert e not in protected and len(neighbors & protected) == 2
        n0 = direct_path_sum(boundary, arcs, holes, {e})
        z = direct_path_sum(boundary, arcs, holes, neighbors | {e})
        assert (len(neighbors), arcs[e].weight, n0, z) == expected
        assert n0 > z << len(neighbors)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    controls()
    counts = Counter()
    graphs = 0
    for length in range(1, 8):
        for ops in generated(length):
            check(ops, counts)
            graphs += 1
    print("Live parent-labelled chains through length 7:", graphs, sorted(counts.items()))
    rng = random.Random(20261208)
    counts = Counter()
    for _ in range(2000):
        check(random_chain(rng, rng.randrange(8, 29)), counts)
    print("2,000 deterministic random parent-labelled chains:", sorted(counts.items()))
