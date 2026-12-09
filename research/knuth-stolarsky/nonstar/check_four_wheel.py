"""Check the finite wheel gates and numerical examples in four-wheel-transfer.md."""

from fractions import Fraction
from itertools import product


vertices = frozenset(range(5))
hub = 4
edges = {frozenset((i, (i + 1) % 4)) for i in range(4)}
edges.update(frozenset((i, hub)) for i in range(4))


def subsets(items):
    choices = list(items)
    for mask in range(1 << len(choices)):
        yield frozenset(x for i, x in enumerate(choices) if mask >> i & 1)


def independent(items):
    return all(not edge <= items for edge in edges)


def isolated(items):
    return frozenset(x for x in items
                     if all(frozenset((x, y)) not in edges for y in items if x != y))


def neighbors(x, items):
    return frozenset(y for y in items if frozenset((x, y)) in edges)


def test_gates():
    counts = [set() for _ in range(6)]
    layouts = 0
    for graph in subsets(vertices):
        choices = [choice for choice in subsets(graph) if independent(choice)]
        assert max(map(len, choices)) <= 2
        mass = len(choices)
        counts[len(graph)].add(mass)
        assert mass.bit_count() <= 1 << (len(graph) - (mass.bit_length() - 1))
        for zeros in subsets(graph):
            layouts += 1
            anchors = isolated(zeros)
            for removed in subsets(zeros):
                assert len(isolated(zeros - removed)) - 2 * len(removed) <= len(anchors)
            assert len(anchors) <= 2
            for choice in subsets(graph - zeros):
                if not independent(choice):
                    continue
                touched = [neighbors(x, anchors) for x in choice]
                assert sum(max(0, len(a) - 1) for a in touched) <= len(set().union(*touched))
    assert layouts == 3**5
    return [sorted(row) for row in counts], layouts


def test_mass():
    for e, d in product(range(1, 10), repeat=2):
        weights = [0, e, 0, d, 0]
        mass = sum(Fraction(1, 1 << sum(weights[i] for i in choice))
                   for choice in subsets(vertices) if independent(choice))
        assert mass == 4 + (1 + Fraction(1, 1 << e)) * (1 + Fraction(1, 1 << d))


def test_endpoint():
    e, d, q = 7, 10, 2
    u = 1
    length = 0
    for shift in (1, 4, 9, 12):
        u *= (1 << shift) + 1
        length += shift + 1
    k = u.bit_length() - 1
    budget = 1 << (length - k)
    b = ((1 << e) + 1) * u
    t = (u << (e + q)) + b
    n = (t << d) + b
    omitted = (1 + (1 << d)) * u
    projected = n - omitted
    assert (u, budget, q + d + 1) == (107189811, 16, 13)
    assert (n, n.bit_length() - 1, n.bit_count()) == (70371504389043, 46, 18)
    assert ((1 + (1 << q)) * u).bit_length() - 1 == k + q
    assert b.bit_length() - 1 == k + e
    assert t.bit_length() - 1 == k + e + q
    assert projected.bit_length() - 1 == 45
    assert omitted.bit_count() == 18
    assert projected.bit_length() - omitted.bit_length() + 1 == 10


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts, layouts = test_gates()
    test_mass()
    test_endpoint()
    print("All-zero independent-set counts by order:", counts)
    print("Induced wheel and weight-support layouts checked:", layouts)
    print("81 multiplier identities and the distinguishing endpoint passed.")
