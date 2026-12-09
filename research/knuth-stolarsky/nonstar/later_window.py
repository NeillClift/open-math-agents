"""Integer checks for the projected star window in later-window.md."""

from collections import Counter
from fractions import Fraction
from itertools import product


def power(exponent):
    return Fraction(2) ** exponent


def ceil_ratio(a, b):
    """Least integer d with a <= b * 2**d, for a >= b > 0."""
    assert a >= b > 0
    return ((a - 1) // b).bit_length()


def population_cap(length, endpoint):
    return power(length - (endpoint.bit_length() - 1))


def replay(ops, initial):
    values = initial.copy()
    for left, right in ops[len(values):]:
        values.append(values[left] + values[right])
    return values


def inspect_suffix(ops, values, k, last_hole, seq):
    """Contract copies and verify the labelled remaining construction."""
    assert seq[-1] == values[k]
    zeros = equal_holes = count = 0
    for i in range(k + 1, len(ops)):
        left, right = (values[j] for j in ops[i])
        zeros += min(left, right) == 0
        value = left + right
        assert value == values[i] >= seq[-1]
        if value == seq[-1]:
            equal_holes += i == last_hole and min(left, right) > 0
            continue
        assert left in seq and right in seq
        if i != last_hole:
            assert seq[-1] in (left, right)
        seq.append(value)
        count += 1
    assert count <= len(ops) - 1 - k - zeros
    return zeros, equal_holes, count


def check(ops, c, k):
    a = replay(ops, [1])
    assert all(a[i] > a[i-1] for i in range(1, len(a)))
    first, last = [i for i in range(1, len(ops)) if i-1 not in ops[i]]
    assert first <= c < k <= last-2
    length, n, x = len(ops)-1, a[-1], a[c]
    budget = population_cap(length, n)
    doubles = [0] * (c + 1)
    increments = []
    for i in range(c+1, k+1):
        p, q = sorted(ops[i], reverse=True)
        assert p == i-1
        doubles.append(doubles[-1] + (p == q))
        if p != q:
            increments.append((i, q))
    if not increments:
        return None
    D = doubles[-1]
    base = replay(ops, a[:c+1] + [x << doubles[i] for i in range(c+1, k+1)])
    seq = a[:c+1] + [x << i for i in range(1, D+1)]
    _, equal, used = inspect_suffix(ops, base, k, last, seq)
    assert n * (x << D) <= a[k] * base[-1]
    assert base[-1] < n and len(seq)-1 == c + D + used
    cap = population_cap(len(seq)-1, base[-1])
    predicted = power(c-k+ceil_ratio(a[k], x))
    assert cap <= predicted * budget
    rebuilt = base.copy()
    for s, l in increments:
        marker = replay(ops, [0]*s + [1 << (doubles[i]-doubles[s])
                                      for i in range(s, k+1)])
        d = D - doubles[s]
        seq = [1 << i for i in range(d+1)]
        zeros, eq, used = inspect_suffix(ops, marker, k, last, seq)
        equal += eq
        assert len(seq)-1 == d+used and marker[-1] > 0
        assert n << d <= (a[k] * marker[-1]) << zeros
        term = a[l] * marker[-1]
        term_cap = population_cap(l + len(seq)-1, term)
        factor = power(l-k+ceil_ratio(a[k], a[l]))
        assert term_cap <= factor * budget
        cap += term_cap
        predicted += factor
        for i in range(len(a)):
            rebuilt[i] += a[l]*marker[i]
    assert rebuilt[:c+1] == a[:c+1] and rebuilt[c+1:k+1] == a[c+1:k+1]
    assert rebuilt[k+1:] == a[k+1:]
    if predicted <= 1:
        assert cap <= budget
    if all(l <= c for _, l in increments):
        m = len(increments)
        uniform = (m+1) * power(ceil_ratio(a[k], x)-D-m)
        assert predicted <= uniform
        if a[k] <= x << (D+1) and m >= 3:
            assert uniform <= 1
    return predicted, equal, any(l > c for _, l in increments)


def circuit(inner_sides, t, e, h, m, ret):
    # The first hole is 16 = 8 + 8 immediately after 9.
    ops = [None, (0, 0), (1, 1), (2, 2), (3, 0), (3, 3), (5, 4)]
    def append(side):
        i = len(ops)-1
        ops.append((i, i if side is None else side))
        return i+1
    for side in inner_sides:
        append(side)
    w = len(ops)-1
    u = append(t)
    append(w)
    for _ in range(e):
        P = append(None)
    S = append(u)
    ops.append((P, P))
    for _ in range(h):
        append(None)
    append(S)
    for _ in range(m):
        X = append(None)
    V = append(S)
    if ret:
        append(X)
        append(V)
    append(None)
    return ops, w, P


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    stats = Counter()
    for sides, e, h, m, ret in product(
            ((0, None, 0, None, 0),
             (1, None, 6, 7, None),
             (0, 0, 0, 0, None),
             (None, None, 0, 6, 7),
             (5, 5, 6, 7, 7)),
            (1, 3), (1, 2), (1, 4), (False, True)):
        for t in (4, 6, 8):
            ops, w, P = circuit(sides, t, e, h, m, ret)
            for c in range(5, P):
                for k in range(c+1, P+1):
                    result = check(ops, c, k)
                    if result is None:
                        continue
                    cost, eq, internal = result
                    stats["windows"] += 1
                    stats["pass"] += cost <= 1
                    stats["internal side"] += internal
                    stats["after w"] += k > w
                    stats["positive hole equalities"] += eq
    ops, w, _ = circuit((0, None, 0, None, 0), 6, 1, 1, 4, False)
    values = replay(ops, [1])
    assert values[:w+1] == [1,2,4,8,9,16,25,26,52,53,106,107]
    assert all(values[t+3] > 2*values[t] for t in range(6, w-2))
    assert check(ops, 6, w)[0] == Fraction(7, 16)
    # The last doubling made by circuit() multiplies V by two; add V for Q=3.
    ops, w, _ = circuit((0, None, 0, None, 0, 10), 11, 2, 1, 4, False)
    ops.append((len(ops)-1, len(ops)-2))
    assert all(parent >= 6 for pair in ops[12:] for parent in pair)
    assert check(ops, 6, 11)[0] == Fraction(7, 16)
    values = replay(ops, [1])
    t, u, U = values[11], values[w+1], values[w+2]
    n = values[-1]
    K = 1 << (n.bit_length()-1-(2+1+4+2))
    assert (t, values[w], u, U, n, K) == (107, 213, 320, 533, 534396, 1024)
    assert 3*K < 2*3*U and 5*3*U < 8*K and 3*u < K and 2*t*3 < K
    assert all(stats[key] > 0 for key in ("windows", "pass", "internal side", "after w"))
    assert stats["positive hole equalities"] == 0
    print(dict(stats))
