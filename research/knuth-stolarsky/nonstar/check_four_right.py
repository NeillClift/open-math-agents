"""Checks for four-right-normal.md. Run with Python 3.10 or later."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def independent_mass(arcs):
    """Exact integer-scaled independence sum on half-open intervals."""
    end = max((i for j, i, w in arcs), default=0)
    totals = [Fraction(1)]
    for i in range(1, end + 1):
        totals.append(totals[-1] + sum(totals[j] / (1 << w)
                                      for j, k, w in arcs if k == i))
    return totals[-1]


def inspect_right(parents, counts):
    # Relative index t=0. Older parent -1 denotes b. All others are right
    # indices, and the other parent of every step i is i-1.
    r, s = [i for i, j in enumerate(parents, 1) if j == -1]
    marks = [0]
    ordinary = []
    for i, j in enumerate(parents, 1):
        marks.append(marks[-1] + (j == i - 1))
        if 0 <= j < i - 1:
            ordinary.append((j, i, marks[i] - marks[j]))
    removed = [arc for arc in ordinary if arc[0] < s]
    retained = [arc for arc in ordinary if arc[0] >= s]
    counts["two uses"] += 1
    if 4 * independent_mass(ordinary) <= 3 * (1 << len(removed)) * independent_mass(retained):
        return
    counts["strict mass ratio"] += 1
    assert all(w == 0 for _, _, w in removed)
    assert all(i <= k or m <= j for (j, i, _), (k, m, _) in combinations(removed, 2))
    for j, i, _ in removed:
        if i < s:
            assert i == r + 1 and j == r - 1
        else:
            assert i == s + 1
            assert j == s - 1 or (s == r + 1 and j == r - 1)
    if any(i == s + 1 and j == r - 1 for j, i, _ in removed) and s == r + 1:
        counts["consecutive, return to Z"] += 1
    if any(i == s + 1 and j == r for j, i, _ in removed) and s == r + 1:
        counts["consecutive, return to T"] += 1


def enumerate_right(n, counts, parents=None, uses=0):
    if parents is None:
        parents = []
    if len(parents) == n:
        if uses == 2:
            inspect_right(parents, counts)
        return
    i = len(parents) + 1
    for j in range(-1 if uses < 2 else 0, i):
        parents.append(j)
        enumerate_right(n, counts, parents, uses + (j == -1))
        parents.pop()


class Star(list):
    def add(self, value):
        assert value in self
        self.append(self[-1] + value)
        return self[-1]

    def double(self, count):
        for _ in range(count):
            self.add(self[-1])
        return self[-1]


def prefix_to_p(u, e, side):
    a = Star([1])
    for ch in bin(u)[3:]:
        a.double(1)
        if ch == "1":
            a.add(1)
    assert a[-1] == u
    if side:
        a.add(1)
    a.double(e)
    return a


def check_boundary(a, prefix, cost, boundary):
    assert len(a) - len(prefix) <= cost and a[-1] == boundary[-1]
    assert all(x in a for x in boundary)
    # Append a suffix that uses every claimed boundary value again.
    for x in boundary * 2:
        a.add(x)


def replacements(prefix, u, q):
    p = prefix[-1]
    b = p + u
    z = p << q
    t = z + b
    v = t + b
    for returns_to_z in (False, True):
        a = Star(prefix)
        a.double(q)
        a.add(2 * p)
        a.add(u)
        a.add(u)
        if returns_to_z:
            a.add(z)
        check_boundary(a, prefix, q + 3 + returns_to_z, [v, v + z] if returns_to_z else [v])
    a = Star(prefix)
    d = a.double(q - 1)
    a.add(p)
    e = a.add(u)
    a.double(1)
    a.add(e)
    a.add(d)
    check_boundary(a, prefix, q + 4, [v, v + t])

    w = t + z
    v = w + b
    for returns in (False, True):
        a = Star(prefix)
        a.double(q)
        a.add(p)
        a.add(u)
        a.double(1)
        if returns:
            a.add(t)
            a.add(z)
        check_boundary(a, prefix, q + (5 if returns else 3), [v, v + w] if returns else [v])

    for beta in (1, 2):
        x = t << beta
        v = x + b
        a = Star(prefix)
        d = a.double(q - 1)
        a.add(p)
        e = a.add(u)
        f = a.add(d)
        g = a.add(e)
        if beta == 1:
            a.add(e)
        else:
            a.add(f)
            a.add(g)
        check_boundary(a, prefix, q + beta + 3, [v])
        if beta == 2:
            # Same constructed value is Y in the beta=1 case.
            assert v == (2 * t + b) + 2 * t

    for beta in range(1, 6):
        # The first interior addition can be absorbed before any further double.
        x = w << beta
        v = x + b
        y = v + x
        new_t = 2 * z + b
        assert t < 2 * z < w and new_t == w
        assert new_t << beta == x and ((new_t << beta) + b) == v and v + x == y


def diagonal(u, e, q):
    prefix = prefix_to_p(u, e, False)
    p = prefix[-1]
    a = Star(prefix[:-1] if q == e - 1 else prefix)
    if q == e - 1:
        v = a.add(u)
        b = a.add(p // 2)
        a.double(q)
        a.add(v)
    elif q == e:
        b = a.add(u)
        a.double(q)
        a.add(u)
    else:
        b = a.add(u)
        a.add(p)
        a.double(q - 1)
        a.add(u)
    t = (p << q) + b
    assert a[-1] == t
    for beta in range(1, 6):
        tail = Star(a)
        x = tail.double(beta)
        v = tail.add(b)
        y = tail.add(x)
        check_boundary(tail, prefix, q + beta + 4, [v, y])


def star_with_pair(first, last, limit):
    a = [1]

    def visit(left, seen):
        top = a[-1]
        seen = seen or top == first
        if top == last:
            return seen
        if left == 0 or top << left < last:
            return False
        ceiling = last if seen else first
        for x in reversed(a):
            if top + x <= ceiling:
                a.append(top + x)
                if visit(left - 1, seen):
                    return True
                a.pop()
        return False

    return visit(limit, False)


if __name__ == "__main__":
    counts = Counter()
    enumerate_right(7, counts)
    assert counts["consecutive, return to Z"] and counts["consecutive, return to T"]
    print("Seven right steps:", dict(counts))
    tests = 0
    for u in (1, 3, 5, 15, 385):
        for e in range(2, 7):
            for side in (False, True):
                prefix = prefix_to_p(u, e, side)
                for q in range(1, 9):
                    replacements(prefix, u, q)
                    tests += 1
            for q in (e - 1, e, e + 1):
                diagonal(u, e, q)
        a = prefix_to_p(u, 0, False)
        a.add(u)
        a.add(u)
        a.add(2 * u)
        a.add(3 * u)
        assert a[-2:] == [5 * u, 8 * u]
    assert not star_with_pair(179, 341, 11)
    assert star_with_pair(179, 341, 12)
    print(f"Passed {tests} groups of boundary-value checks, 75 diagonals, "
          "and the sharp 11/12-step star boundary for (179,341).")
