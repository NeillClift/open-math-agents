"""Check direct physical two-hole DAGs against six prerequisite positions.

Python 3.10+. The independent enumeration uses only the three ordinary pieces,
their optional exterior jumps and the six raw weights. The physical DAG is
built with the labelled operands before evaluating any graph choices.
"""
from collections import Counter
from functools import lru_cache
from itertools import product


class Chain:
    def __init__(self):
        self.values = [1]
        self.gates = [None]

    def add(self, left, right):
        value = self.values[left] + self.values[right]
        assert value > self.values[-1]
        self.values.append(value)
        self.gates.append((left, right))
        return len(self.values) - 1

    def doubles(self, index, count):
        for _ in range(count):
            index = self.add(index, index)
        return index


def piece(chain, start, previous, ops):
    # Position -1 represents the physical X immediately preceding V at 0.
    physical = {-1: previous, 0: start}
    for i, op in enumerate(ops, 1):
        minor = i - 1 if op == "D" else op
        assert minor == i - 1 or -1 <= minor < i - 1
        physical[i] = chain.add(physical[i - 1], physical[minor])
    return physical[len(ops)]


def fork(chain, U, u, e, q, length):
    P = chain.doubles(U, e)
    S = chain.add(P, u)
    Z = chain.doubles(P, q)
    T = chain.add(Z, S)
    X = chain.doubles(T, length)
    V = chain.add(X, S)
    return X, V, S


def middle_cases():
    yield "coincident", (-1,), None
    yield "adjacent", (-1, 0), None
    # 'earlier' choices refer to V or newer and never to X after the return.
    for inner in ((), ("D",), (0,), ("D", 0), (0, 0), (0, "D", 1)):
        w = 1 + len(inner)
        for t in range(w):
            yield "separated", (-1,) + inner + (t, w), t


def physical(left, left_flag, e1, q1, d1, mid, right, e2, q2, d2):
    kind, middle, t = mid
    chain = Chain()
    U1 = piece(chain, 0, 0, left)
    u1 = U1 - 1 if left_flag else U1
    X1, V1, S1 = fork(chain, U1, u1, e1, q1, d1)
    U2 = piece(chain, V1, X1, middle)
    u2, w2 = U2 - 1, U2 - 2
    assert chain.gates[U2] == (u2, w2)
    if kind == "coincident":
        assert U2 == V1 + 1 and w2 == X1 and chain.gates[u2] == (w2, S1)
    elif kind == "adjacent":
        assert w2 == V1 and chain.gates[u2] == (w2, X1)
    else:
        assert w2 > V1 and chain.gates[u2] == (w2, V1 + t)
    X2, V2, _ = fork(chain, U2, u2, e2, q2, d2)
    last = piece(chain, V2, X2, right)
    holes = [i for i in range(1, last + 1) if i - 1 not in chain.gates[i]]
    assert len(holes) == 2
    return chain.values[last], last


@lru_cache(maxsize=None)
def interval_sums(ops, left_flag, right_flag):
    # For each pair of disabled boundary flags, count all independent sets
    # exactly, on the scale 2^(the number of genuine chronological doublings).
    doubles = [i for i, op in enumerate(ops, 1) if op == "D"]
    jumps = []
    for i, op in enumerate(ops, 1):
        if op == "D":
            continue
        sites = frozenset(range(op + 1, i + 1))
        left = left_flag and i == 1
        right = right_flag and i == len(ops)
        jumps.append((sites, len(sites.intersection(doubles)), left, right))
    sums = [0] * 4
    for bits in range(1 << len(jumps)):
        used = set()
        weight = flags = 0
        for j, (sites, w, left, right) in enumerate(jumps):
            if bits & (1 << j):
                if used.intersection(sites):
                    break
                used.update(sites)
                weight += w
                flags |= int(left) | (int(right) << 1)
        else:
            for disabled in range(4):
                if not (flags & disabled):
                    sums[disabled] += 1 << (len(doubles) - weight)
    assert not left_flag or (jumps and jumps[0][2])
    assert not right_flag or (jumps and jumps[-1][3])
    return sums, len(doubles), len(jumps)


def root_choices(e, q, d):
    # Each entry is (left child selected, right child selected, scaled activity).
    yield False, False, 1 << (e + q + d)
    for left, right in product((False, True), repeat=2):
        yield left, right, 1 << (e + d - int(left) * e - int(right) * d)


def compare_graph(left, left_flag, mid, right, first, second):
    A, da, na = interval_sums(left, False, left_flag)
    M, dm, nm = interval_sums(mid[1], True, True)
    B, db, nb = interval_sums(right, bool(right and right[0] == -1), False)
    n = sum(
        w1 * w2 * A[int(l1) << 1] * M[int(r1) | (int(l2) << 1)] * B[int(r2)]
        for l1, r1, w1 in root_choices(*first)
        for l2, r2, w2 in root_choices(*second)
    )
    doubles = da + dm + db + sum(first) + sum(second)
    positions = na + nm + nb + 6
    return n, positions + doubles


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for the exact replay")
    c = Counter()
    left_options = [(("D", 0), False, (2, 3)), (("D", 0, 1), True, (1, 2))]
    rights = ((), ("D",), ("D", 0), ("D", "D", 0, 1),
              (-1,), (-1, 0), (-1, 0, 1, 2), (-1, "D", 0, 1))
    for (left, flag, e_options), mid, right in product(left_options, middle_cases(), rights):
        for e1, q1, d1, e2, q2, d2 in product(e_options, (2, 3), (1, 3),
                                               (1, 2), (2, 3), (1, 2)):
            # q2=2 is the surviving h=1 form; q2=3 stress-tests the identity.
            first, second = (e1, q1, d1), (e2, q2, d2)
            real = physical(left, flag, *first, mid, right, *second)
            graph = compare_graph(left, flag, mid, right, first, second)
            assert real == graph, (left, mid, right, first, second, real, graph)
            c[mid[0]] += 1
            if right and right[0] == -1:
                c["terminal return"] += 1
    # Both ends of the middle may exclude exactly one and the same ordinary jump.
    same, _, _ = interval_sums((-1,), True, True)
    touching, _, _ = interval_sums((-1, 0), True, True)
    assert same == [2, 1, 1, 1] and touching == [3, 2, 2, 1]
    print(dict(c))
    print("Middle masses with flags free, left blocked, right blocked, both blocked:",
          same, touching)


if __name__ == "__main__":
    main()
