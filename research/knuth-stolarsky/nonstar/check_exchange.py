"""Construct and check the one-use bypass exchange on all live fixed-parent chains of a given length."""
from collections import Counter
from fractions import Fraction
import argparse

from check_spines import generated


def exchange(values, parents):
    holes = [i for i in range(1, len(values)) if i - 1 not in parents[i]]
    if len(holes) != 1:
        return None
    t, = holes
    p = max(parents[t])
    uses = [(i, j) for i in range(t + 1, len(values))
            for j in parents[i] if p < j < t]
    if len(uses) != 1:
        return None
    r, used = uses[0]
    assert used == t - 1 and r - 1 in parents[r]
    sides = []
    for j in range(p + 1, t):
        a, b = parents[j]
        side = b if a == j - 1 else a
        assert j - 1 in (a, b) and side < p
        sides.append(values[side])

    new = list(values[:p+1]) + list(values[t:r])
    for u in [values[p]] + sides:
        new.append(new[-1] + u)
    assert new[-1] == values[r]
    new.extend(values[r+1:])
    assert len(new) == len(values) and new[-1] == values[-1]
    assert all(new[i] > new[i-1] and new[i]-new[i-1] in new[:i]
               for i in range(1, len(new)))
    return new


def three_zeros():
    weights = [0, 4, 0, 8, 0, 16]
    terms = [s for s in range(64) if s & 21 == s or s & 42 == s] + [33, 36]
    assert len(terms) == len(set(terms)) == 17
    assert not any(s & (s << 1) for s in terms)
    mass = sum(Fraction(1, 1 << sum(w for i, w in enumerate(weights) if s & (1 << i))) for s in terms)
    binade = mass.numerator.bit_length() - mass.denominator.bit_length()
    pop = mass.numerator.bit_count()
    assert binade == 3 and pop == 9 > 2 ** (6 - binade)
    print("Three-zero abstract obstruction:", mass, "population", pop, "budget", 2 ** (6 - binade))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (omit -O).")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=8)
    args = parser.parse_args()
    three_zeros()
    passed = Counter()
    for values, parents in generated(args.depth):
        holes = [i for i in range(1, len(values)) if i - 1 not in parents[i]]
        if len(holes) == 1:
            t, = holes
            k = sum(j < t for i in range(t, len(parents)) for j in parents[i])
            rewritten = exchange(values, parents)
            if k == 3:
                assert rewritten is not None
            if rewritten is not None:
                passed[k] += 1
    print("Verified same-length star rewrites by crossing count at length", args.depth, sorted(passed.items()))
    if args.depth == 9:
        assert passed == {3: 36063, 4: 68826, 5: 61233, 6: 24968, 7: 4110, 8: 192}
