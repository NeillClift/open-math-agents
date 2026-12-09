"""Labelled controls for the approach to the first fork and the repair after S."""
from itertools import product
from collections import Counter


def lg(x):
    return x.bit_length() - 1


class Chain:
    def __init__(self):
        self.values = [1]
        self.parents = [None]

    def add(self, a, b):
        value = self.values[a] + self.values[b]
        assert value > self.values[-1]
        self.values.append(value)
        self.parents.append((a, b))
        return len(self.values) - 1

    def doubles(self, start, number):
        for _ in range(number):
            start = self.add(start, start)
        return start


def tail(c, x, t, e, m, returning):
    u = c.add(x, t)
    U = c.add(u, x)
    P = c.doubles(U, e)
    S = c.add(P, u)
    T = c.add(c.doubles(P, 2), S)
    X = c.doubles(T, m)
    V = c.add(X, S)
    if returning:
        c.add(c.add(V, X), V)
    return U, S, X


def run(a, sides, alpha, ha, ma, e, m, returning, stats):
    c = Chain()
    for x, y in [(0, 0), (1, 0), (2, 1), (3, 3), (4, 4), (5, 5)]:
        c.add(x, y)
    j = len(c.values) - 1
    y = c.values[j]
    v = j
    for slot in sides:
        v = c.add(v, slot)
    assert c.values[v] < 2*y
    cut = c.add(v, j)
    p = c.doubles(cut, alpha)
    z = c.add(p, v)
    r = c.add(p, p)
    i1 = c.add(c.doubles(r, ha), z)
    t = c.doubles(i1, ma)
    w = c.add(t, z)
    U, S, X = tail(c, w, t, e, m, returning)
    vals = c.values
    n = vals[-1]
    L = len(vals) - 1
    B = 1 << (L-lg(n))
    H = L-cut
    s = L-r-2
    assert L == j+a+1+H == j+a+alpha+s+5

    def projection(postcut, seeds, injections=()):
        row = [0]*len(vals)
        for index, weight in seeds:
            row[index] = weight
        skipped = 0
        for pos in range(postcut+1, len(vals)):
            left, right = c.parents[pos]
            if pos in (i1, w) and injections:
                row[pos] = row[left] + int(pos in injections)
            else:
                row[pos] = row[left] + row[right]
                if pos not in (i1, w) and not (row[left] and row[right]):
                    skipped += 1
            assert row[pos] >= row[pos-1]
        return row[-1], skipped

    C, _ = projection(r, [(r, 1)])
    c1, H1 = projection(r, [], (i1,))
    c2, H2 = projection(r, [], (w,))
    D = c1+c2
    G = (2*C+D) << alpha
    W = G+D
    assert n == 2*vals[p]*C+vals[z]*D == y*G+vals[v]*W
    assert projection(cut, [(v, 1), (cut, 1)])[0] == W
    assert projection(cut, [(v, 1), (cut, 2)])[0] == W+G
    assert C <= (c1 << H1) and C <= (c2 << H2)
    assert (y*(G+W)).bit_count() <= 1 << (j+1+H-lg(y*(G+W)))
    d = sum(vals[slot] for slot in sides)
    for slot in sides:
        part = vals[slot]*W
        cost = 1 << (slot+H-lg(part))
        assert part.bit_count() <= cost and (cost << (a-1)) <= B
    if a >= 3:
        assert (a+1) <= 1 << (a-1)
        stats["long approach"] += 1
    if a == 2 and len(set(sides)) == 2:
        delta = j-max(sides)
        if (d*W) << (delta+1) >= 1 << lg(n):
            assert (1 << (max(sides)+1+H-lg(d*W))) <= B//2
            stats["grouped"] += 1
        elif 3*D < 2*C:
            M = 1 << (j+s-lg(y*C))
            assert 3*d < 2*y and 6*n < (23*y*C << (alpha+1))
            assert n.bit_count() <= 15*M <= B
            stats["fifteen"] += 1
    Q = 3 if returning else 1
    K = 1 << (lg(n)-e-m-3)
    band = 3*K < 2*vals[U]*Q and 5*vals[U]*Q < 8*K
    if e == 1:
        # Substitute an actual parent in the stored prefix, and validate each gate.
        delta = vals[w]-vals[t]
        assert vals[z] == delta
        repair = Chain()
        repair.values = vals[:S+1]
        repair.parents = c.parents[:S+1]
        newT = repair.add(repair.doubles(S, 2), z)
        newX = repair.doubles(newT, m)
        newV = repair.add(newX, S)
        if returning:
            repair.add(repair.add(newV, newX), newV)
        assert newX == X and repair.values[X] == vals[X]
        assert len(repair.values) == len(vals) and repair.values[-1] == n
        assert sum(k-1 not in pp for k, pp in enumerate(repair.parents) if k) == 1
        stats["rewrite"] += 1
        if band:
            stats["rewrite inside band"] += 1
    stats["rows"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    counts = Counter()
    for sides in [(0,), (1,), (0, 1), (1, 0), (1, 1), (2, 4), (3, 5),
                  (0, 2, 3), (1, 2, 3, 4)]:
        for args in product((1, 2, 3), (1, 3), (2, 4), (1, 2, 4), (2, 4, 7), (False, True)):
            run(len(sides), sides, *args, counts)
    assert all(counts[k] for k in ("grouped", "fifteen", "rewrite inside band", "long approach"))
    print(dict(counts))
