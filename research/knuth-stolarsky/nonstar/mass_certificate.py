"""Uniform two-site cover bounds. Python 3.10+, no external packages."""
from fractions import Fraction
from itertools import combinations_with_replacement


def max_population_twice(terms, large):
    # A large term costs half a unit, except for unshifted full-mass
    # terms. If f of those occur, their combined cap is popcount(f).
    return 2*terms - large + int(large != 0)


def worst_score(covers, right_arcs):
    """Upper bound for 4 * 2**delta * popcount(B)/U."""
    ordinary = covers - 2*right_arcs
    assert ordinary >= 0
    maximum = 0
    for scale in (1, 2):  # binade of full parent-pair M relative to A
        for po in range(ordinary + 1):
            for pp in range(right_arcs + 1):
                mass = ordinary + po + scale*(right_arcs + pp)
                # Each large term is strictly below twice its threshold.
                shift = (mass-int(po+pp != 0)).bit_length()-1
                quarters = (2*max_population_twice(ordinary, po)
                            + (2//scale)*max_population_twice(right_arcs, pp))
                maximum = max(maximum, quarters << shift)
    return maximum


def worst_single(covers):
    return worst_score(covers, 0)


def analyse(ops):
    """Check the parent-pair contraction and both binade families exactly."""
    vals = [1]
    marks = [0]
    arcs = []
    holes = []
    for i, (a, b) in enumerate(ops[1:], 1):
        vals.append(vals[a]+vals[b])
        assert vals[-1] > vals[-2]
        marks.append(marks[-1]+int(a == b == i-1))
        if a == b == i-1:
            continue
        if i-1 not in (a, b):
            holes.append(i)
        for j in (a, b):
            if j < i-1:
                arcs.append((j, i, marks[i]-marks[j]))
    if len(holes) != 2:
        return None
    t, u = holes
    by_type = [[], [], [], []]
    for j, i, w in arcs:
        by_type[(j < t <= i)+2*(j < u <= i)].append((j, i, w))
    H, left, right, shared = by_type
    k = len(left)+len(right)+len(shared)
    pairs = [(l, r) for l in left for r in right if l[1] <= r[0]]
    covers = len(pairs)+len(shared)
    assert covers >= 2*len(right)
    def mass(graph):
        ranks = [Fraction(1)]
        for i in range(1, len(ops)):
            ranks.append(ranks[-1]+sum(ranks[j] / (1 << w) for j, end, w in graph if end == i))
        return ranks[-1]
    def term(graph, cover):
        rest = [e for e in graph if all(e[1] <= j or i <= e[0] for j, i, _ in cover)]
        return mass(rest)/2**sum(w for _, _, w in cover)
    def binade(x):
        g = x.numerator.bit_length()-x.denominator.bit_length()
        return g-(x < Fraction(2)**g)
    A = mass(H)
    full = Fraction(vals[-1], 1 << marks[-1])
    first_parents = [l for l in left if l[1] == t]
    singles = [term(H, [s]) for s in shared]
    singles += [term(H, [l, r]) for l, r in pairs if l[1] != t]
    merged = [sum(term(H, [l, r]) for l in first_parents) for r in right]
    assert len(singles)+2*len(merged) == covers and full == sum(singles)+sum(merged)
    M = sum(term(H, [l]) for l in first_parents)
    assert M == A * vals[t]/vals[t-1] and A < M < 2*A
    p, q = max(ops[t]), min(ops[t])
    G = [z for z in H if z[1] <= p or z[0] >= t]
    factor = 1
    if p == q:
        factor = 2
    else:
        G.append((q, t, marks[p]-marks[q]))
    assert factor*mass(G) == M
    assert all(factor*term(G,[r]) == value for r, value in zip(right, merged))
    assert len(G) == len(H) - (t-1-p) + int(p != q)
    U = Fraction(2)**(len(H)-binade(A))
    population = full.numerator.bit_count()
    assert 4*Fraction(2)**(binade(full)-binade(A))*population <= U*worst_score(covers,len(right))
    return (vals[-1], k, len(left), len(right), len(shared), covers,
            worst_single(covers), worst_score(covers,len(right)))


def live_chains(length):
    def visit(values, ops):
        if len(ops) == length+1:
            needed = {length}
            for i in range(length, 0, -1):
                if i in needed:
                    needed.update(ops[i])
            if len(needed) == len(ops):
                yield ops
            return
        for a,b in combinations_with_replacement(range(len(ops)), 2):
            n = values[a]+values[b]
            if n > values[-1]:
                yield from visit(values+(n,),ops+((a,b),))
    yield from visit((1,), ((),))


def signatures():
    unresolved = {}
    for k in range(5, 15):
        mixed = []
        separate = []
        for left in range(2, k):
            for right in range(1, k-left+1):
                shared = k-left-right
                if min(left+shared, right+shared)<4:
                    continue  # separate structural case; no inference by this line alone
                covers = left*right+shared
                if worst_score(covers, right) > 1 << k:
                    (mixed if shared else separate).append((left,right,shared))
        unresolved[k] = (mixed,separate)
    return unresolved


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for k, (mixed,separate) in signatures().items():
        print(k, "mixed:", mixed, "separate:", separate)
    total = both = hits = 0
    for n in range(1,8):
        for ops in live_chains(n):
            total += 1
            outcome = analyse(ops)
            if outcome:
                both += 1
                hits += outcome[-1] <= 1 << outcome[1]
    print("Live chains through length 7, two-site, count-certified:", total,both,hits)
    example = ((),(0,0),(1,0),(1,1),(3,2),(4,2),(5,2),(6,2),
               (7,4),(7,7),(9,8),(10,8),(11,8),(12,8),(13,0))
    print("Shared signed example:",analyse(example))
