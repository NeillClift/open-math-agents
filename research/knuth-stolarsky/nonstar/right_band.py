"""Exact controls for right-band.md. Run with Python 3.10+ and assertions enabled."""

from collections import Counter
from itertools import product


def lam(n):
    return n.bit_length() - 1


def extensions(size, remaining):
    yield ()
    if remaining:
        for index in range(size):
            for rest in extensions(size + 1, remaining - 1):
                yield (index,) + rest


def terminal(x, v, returned, choices):
    values = [v]
    if returned:
        values.append(v + x)
    for index in choices:
        values.append(values[-1] + values[index])
    return values


def star(values):
    seen = {values[0]}
    assert values[0] == 1
    for prev, value in zip(values, values[1:]):
        assert value > prev and value - prev in seen
        seen.add(value)
    return values[-1]


def multiplier(base, m, returned, choices):
    chain = [1] if base == 1 else [1, 2, 4, 5]
    for _ in range(m):
        chain.append(2 * chain[-1])
    x = chain[-1]
    chain.extend(terminal(x, x + 1, returned, choices))
    assert len(chain) - 1 == m + 1 + int(returned) + len(choices) + (3 if base == 5 else 0)
    return star(chain)


def actual_prefix(gates):
    values = [1]
    misses = 0
    for left, right in gates:
        misses += len(values) - 1 not in (left, right)
        value = values[left] + values[right]
        assert value > values[-1]
        values.append(value)
    assert misses == 1
    return values


def repaired_endpoint(P, u, m):
    if m in (1, 2):
        d, E = 2 * P, 3 * P + u
        tail = [d, 3 * P, E, d + E, d + 2 * E]
        tail += [d + 3 * E] if m == 1 else [2 * d + 3 * E, 3 * d + 5 * E]
    else:
        assert m == 3
        E, T = 4 * P + u, 5 * P + u
        both = E + T
        tail = [2 * P, 4 * P, E, T, both, 2 * both, 4 * both, 4 * both + T]
    available = {P, u}
    previous = P
    for following in tail:
        assert following > previous and following - previous in available
        available.add(following)
        previous = following
    assert len(tail) == m + 5
    assert previous == ((5 * P + u) << m) + P + u
    return previous


def check_markers(P, u, m, choices, F, Q, n, allowance, L, counts):
    d, H = choices.count(0), Q - F
    if d == 0 or F - H >= H:
        return
    V = repaired_endpoint(P, u, m)
    W = repaired_endpoint(P, u, m + 1)
    s = len(choices) - d
    assert H * W < n < 2 * H * W
    assert H == star([1] + [v for i, v in enumerate(terminal(1, 0, True, choices)[2:]) if choices[i] != 0])
    caps = [1 << (L - d - lam(H * W))]
    parts = [H * W]
    for marked, index in enumerate(choices):
        if index != 0:
            continue
        values, scalar = [0, 0], [1]
        zero_count = 0
        for step, older in enumerate(choices):
            pred = values[-1]
            if older == 0:
                values.append(pred + int(step == marked))
            else:
                other = values[older]
                values.append(pred + other)
                if pred and other:
                    scalar.append(pred + other)
                else:
                    zero_count += 1
        z = values[-1]
        assert z == star(scalar) and len(scalar) - 1 == s - zero_count
        assert H <= z << zero_count and n < (3 * V * z) << zero_count
        parts.append(V * z)
        caps.append(1 << (L - 1 - d - zero_count - lam(V * z)))
    assert sum(parts) == n
    assert all(z.bit_count() <= cap for z, cap in zip(parts, caps))
    assert all((cap << d) <= 2 * allowance for cap in caps)
    if d >= 3 or (d == 2 and V * (F - H) <= (P + u) * H):
        assert sum(caps) <= allowance
        counts["marked suffixes with at least three uses" if d >= 3 else "two-use mass test"] += 1


def check_case(prefix, t_index, e, m, returned, choices, counts):
    w, t = prefix[-1], prefix[t_index]
    i, g = len(prefix) - 1, len(choices) + int(returned)
    u, U = w + t, 2 * w + t
    P = U << e
    S, T = P + u, 5 * P + u
    # This replacement uses only star additions after P.
    local = [P, 2 * P, 4 * P, 5 * P, T]
    available = set(prefix) | {u, U, P}
    for previous, following in zip(local, local[1:]):
        assert following > previous and following - previous in available
        available.add(following)
    X = T << m
    n = terminal(X, X + S, returned, choices)[-1]
    Q = star(terminal(1, 1, returned, choices))
    f_chain = terminal(0, 1, returned, choices)
    F = star(f_chain[int(returned):])
    assert F <= Q <= 2 * F
    assert n == X * Q + S * F
    assert n == ((5 * U * Q) << (e + m)) + ((U * F) << e) + ((u * Q) << m) + u * F
    top = 1 << lam(n)
    K = top >> (e + m + 3)
    assert K > 0
    counts["labelled rows"] += 1
    if not (3 * K < 2 * U * Q and 5 * U * Q < 8 * K and u * Q < K):
        return
    counts["band rows"] += 1
    L = i + e + m + 7 + g
    allowance = 1 << (L - lam(n))
    assert allowance * K == 16 << (i + g)
    if returned and m in (1, 2):
        check_markers(P, u, m, choices, F, Q, n, allowance, L, counts)
    A = (U * multiplier(5, m, returned, choices)) << e
    B = u * multiplier(1, m, returned, choices)
    C, D = X * Q, S * F
    assert A + B == C + D == n
    caps = [(5 * U * Q, 8), (U * F, 4), (u * Q, 4), (u * F, 4)]
    for value, units in caps:
        assert 16 * value.bit_count() <= units * allowance
    tests = (A >= top, B >= (K << m), C >= top, D >= (K << (e + 1 - int(returned))))
    for label, passed, value, cost, gates in zip(
        "ABCD", tests, (A >> e, B, C >> m, D), (8, 4, 8, 4),
        (i + m + 6 + g, i + m + 2 + g, i + e + 6 + g, i + e + 3 + g - int(returned))
    ):
        if passed:
            counts[label] += 1
            assert 16 * (1 << (gates - lam(value))) <= cost * allowance
            assert n.bit_count() <= allowance
    if not any(tests):
        counts["all four miss"] += 1
        assert (8 * (1 << e) - 1) * (1 << m) * K < (1 << e) * U * (5 * (1 << m) * Q + F)
        if m == 1:
            assert 21 * U * Q < 32 * K
        four_y = allowance // 4
        if returned and 2 * u * F >= K:
            assert 8 * (u * F).bit_count() <= allowance
            four_y = allowance // 8
        for large, small, distance in ((A, B, e + 4), (C, D, m + 3 + int(returned))):
            carry_count = large.bit_count() + small.bit_count() - n.bit_count()
            assert carry_count >= lam(n) - lam(small) >= distance
            assert n.bit_count() <= allowance + four_y - distance
        if returned:
            assert 3 * F * ((1 << (e + 1)) + 1) < 2 * Q * (1 << (e + 1))
    return tests, n, K, F, Q


def check_terminal_bounds():
    reused = small_ratio = 0
    for choices in extensions(2, 5):
        F = terminal(0, 1, True, choices)[-1]
        Q = terminal(1, 1, True, choices)[-1]
        g, H, J = len(choices) + 1, Q - F, 2 * F - Q
        assert (J > 0) == (0 in choices)
        if J == 0:
            assert Q == 2 * F
            continue
        reused += 1
        assert H <= 1 << (g - 2)
        if 15 * F < 8 * Q:
            small_ratio += 1
            assert F > 8 * J and Q >= 17 and g >= 5
            if g == 5:
                assert (J, H, F, Q) == (1, 8, 9, 17)
    assert reused and small_ratio
    print("Reused-V terminal schedules, including e=1 ratio survivors:", reused, small_ratio)


def main():
    assert __debug__, "Enable assertions for the replay"
    first = actual_prefix([(0, 0), (1, 0), (1, 1), (3, 2)])
    second = actual_prefix([(0, 0), (1, 1), (2, 0), (2, 2), (4, 3),
                            (5, 5), (6, 6)])
    counts = Counter()
    for prefix, t_index in ((first, 3), (second, 5)):
        for returned in (False, True):
            for choices in extensions(1 + int(returned), 6 - int(returned)):
                for e, m in product((1, 2, 3, 6, 10), (1, 2, 3, 4, 5, 9)):
                    check_case(prefix, t_index, e, m, returned, choices, counts)
    # Six doublings after W followed by repeated uses of V also exercise the
    # marked bounds directly; this proof needs J < H, independently of the band.
    deep = Counter()
    for m, references in product((1, 2), (2, 3)):
        choices = tuple(range(1, 7)) + (0,) * references
        P, u = 72, 11
        V = repaired_endpoint(P, u, m)
        X = V - P - u
        n = terminal(X, V, True, choices)[-1]
        F, Q = terminal(0, 1, True, choices)[-1], terminal(1, 1, True, choices)[-1]
        L = 4 + 2 + m + 7 + 1 + len(choices)
        check_markers(P, u, m, choices, F, Q, n, 1 << (L - lam(n)), L, deep)
    assert all(counts[name] > 0 for name in ("A", "B", "C", "D", "all four miss"))
    assert deep["marked suffixes with at least three uses"] == deep["two-use mass test"] == 2
    print(dict(counts))
    examples = [
        (3, False, (0, 0, 0, 2, 3), (False, True, False, False), 33561),
        (5, False, (0, 0, 0, 2, 3), (False, False, False, False), 131505),
        (4, True, (0, 1, 0, 3), (False, False, False, True), 65877),
    ]
    for m, returned, choices, flags, n in examples:
        actual = check_case(first, 3, 2, m, returned, choices, Counter())
        assert actual == (flags, n, 128, 7 if returned else 11, 11)
    check_terminal_bounds()


if __name__ == "__main__":
    main()
