"""Exact checks for the repeated-top four-crossing estimates in five-crossings.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import argparse

from check_five import binade, holes, jumps, mass, power


def repeated_top(values, ops, t, D, H, later):
    h = len(H)
    L = len(ops) - 1
    assert len(later) == 2 and all(arc[0] == t - 1 for arc in later)
    A = mass(H, L)
    g = binade(A)
    K = power(g)
    U = power(h - g)
    B = Fraction(values[-1], 1 << D[-1])
    assert h + 3 == L - D[-1] and binade(B) <= g + 2
    if binade(B) < g + 2:
        return "lower binade"
    p = max(ops[t])
    m = t - 1 - p
    b = values[t - 1]
    M = A * values[t] / b
    Y = B - M
    links = [[z for z in H if z[1] <= j or i <= z[0]] for j, i, _ in later]
    w, w2 = (arc[2] for arc in later)
    assert Y == sum(mass(link, L) / (1 << arc[2]) for link, arc in zip(links, later))
    if w == 0 and links[0] == H:
        return "default"
    pair = links[0] + [(*later[1][:2], w2 - w)]
    pair_mass = mass(pair, L)
    assert pair_mass == (1 << w) * Y
    initial_cap = power(h + 1 - m - binade(M))
    if initial_cap + power(len(pair) - binade(pair_mass)) <= 2 * U:
        return "nested pair"
    assert M > 3 * K and Y < K
    if initial_cap + sum(power(len(link) - binade(mass(link, L))) for link in links) <= 2 * U:
        return "separate later links"
    right = [arc for arc in H if arc[0] >= t]
    graph = [arc for arc in H if arc[1] <= p] + right
    gp = mass(graph, L)
    assert gp == A * values[p] / b and len(graph) == h - m
    assert Fraction(3, 2) * K < gp < 2 * K
    if m >= 2:
        assert initial_cap + 2 * (m + 1) * U / (1 << m) <= 2 * U
        return "bypass length"
    sides = list(ops[t - 1])
    sides.remove(p)
    u, = sides
    small = [arc for arc in H if arc[1] <= u] + right
    cap_u = power(len(small) - binade(mass(small, L)))
    assert cap_u <= U / 2
    if cap_u <= U / 4:
        assert initial_cap + U + 2 * cap_u <= 2 * U
        return "earlier operand"
    removed = [arc for arc in graph if arc not in small]
    assert len(removed) == len(graph) - len(small)
    assert all(wi == 0 for _, _, wi in removed)
    assert all(i <= k or l <= j for (j, i, _), (k, l, _) in combinations(removed, 2))
    assert values[p] > 3 * values[u] and values[t] == 2 * values[p]
    projected = [1]
    for i, parents in enumerate(ops[1:], 1):
        if i == t - 1:
            projected.append(values[p])  # This old index now redirects to P.
        else:
            projected.append(sum(projected[j] for j in parents))
    compressed = projected[:t - 1] + projected[t:]
    assert all(v > compressed[i] and v - compressed[i] in compressed[:i+1]
               for i, v in enumerate(compressed[1:]))
    assert Fraction(projected[-1], 1 << D[-1]) == M + Fraction(values[p], b) * Y
    if projected[-1].bit_length() == values[-1].bit_length():
        return "projected star chain"
    return "remaining four-crossing pattern"


def inspect(values, ops):
    missing = holes(ops)
    if len(missing) != 1:
        return
    t, = missing
    D, arcs = jumps(ops)
    X = [a for a in arcs if a[0] < t <= a[1]]
    later = [a for a in X if a[1] > t]
    if len(X) == 4 and all(a[0] == t - 1 for a in later):
        H = [a for a in arcs if not a[0] < t <= a[1]]
        return repeated_top(values, ops, t, D, H, later)


def digit_tail(u_bits, e, a, D):
    values, ops = [1], [()]

    def put(i, j):
        ops.append((i, j))
        values.append(values[i] + values[j])
        return len(values) - 1

    def doubles(i, count):
        for _ in range(count):
            i = put(i, i)
        return i

    u = 0
    for bit in u_bits[1:]:
        u = doubles(u, 1)
        if bit == "1":
            u = put(u, 0)
    p = doubles(u, e)
    b = put(p, u)
    t = put(p, p)
    t = put(doubles(t, a), b)
    put(doubles(t, D), b)
    return values, ops


def controls():
    # Arbitrary star prefix for u is sufficient for these classification tests.
    for u, e, a, D, expected in [(15, 4, 1, 9, "projected star chain"),
                                 (385, 2, 1, 4, "remaining four-crossing pattern")]:
        values, ops = digit_tail(bin(u)[2:], e, a, D)
        why = inspect(values, ops)
        assert why == expected
        print(values[-1], why)
    for j in range(2, 8):
        m = 1 << j
        for D in (2 * m, 2 * m + 1, 3 * m):
            u = (1 << m) - 1
            p = u << m
            b = p + u
            n = ((4 * p + b) << D) + b
            length = 2 * m + j + D + 4
            assert n.bit_count() == 4 * m == 1 << (length - n.bit_length() + 1)
    print("18 equality-family controls passed")
    tested = carried = 0
    for u in range(1, 513):
        k = u.bit_length() - 1
        V = 1 << (u.bit_count() - 1)  # binary star prefix
        for e in range(1, 6):
            for d in range(e, 7):
                for a in range(1, 6):
                    b = ((1 << e) + 1) * u
                    top = (u << (e + a + 1)) + b
                    n = (top << d) + b
                    assert n // u == (1 << (e + d + a + 1)) + ((1 << e) + 1) * ((1 << d) + 1)
                    tested += 1
                    if (n.bit_length()-1, b.bit_length()-1, top.bit_length()-1) != (
                        k+d+e+a+2, k+e, k+e+a+1
                    ):
                        continue
                    carries = top.bit_count() + b.bit_count() - n.bit_count()
                    assert carries >= d+a+2 and n.bit_count() <= 5*V - (d+a+2)
                    carried += 1
    print(tested, "simple tails checked,", carried, "in the counted-carry case")
    for count in range(1, 9):
        ops = [()]
        for start in range(0, 4 * count, 4):
            ops.extend([(start, start), (start+1, start), (start+1, start+1),
                        (start+3, start+2)])
        ops.append((4*count, 0))
        D, arcs = jumps(ops)
        sites = holes(ops)
        assert len(sites) == count
        for t in sites:
            anchor = next(z for z in arcs if z[:2] == (t-1, t+1))
            assert anchor[2] == 0 and sum(anchor[0] < s <= anchor[1] for s in sites) == 1
            arcs.remove(anchor)
            assert all((z[0] < t <= z[1]) == (z[0] < anchor[1] and anchor[0] < z[1])
                       for z in arcs)
        assert mass(arcs, len(ops)-1) == Fraction(7**count + 1, 1 << D[-1])
    print("8 multiple-site cover examples checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for this checker.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=8)
    args = parser.parse_args()
    controls()
    from check_spines import generated
    counts = Counter()
    for values, operations in generated(args.depth):
        why = inspect(values, operations)
        if why is not None:
            counts[why] += 1
    print("length", args.depth, "repeated top", sum(counts.values()), dict(counts))
