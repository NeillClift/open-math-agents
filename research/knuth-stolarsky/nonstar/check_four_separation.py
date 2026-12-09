"""Replay the two-use separation and pure-doubling controls with exact integers.

Run next to check_four_bounds.py. An optional first argument gives the folder
containing that earlier checker when working on a separate copy of this file.
"""
from fractions import Fraction
from pathlib import Path
import sys

if len(sys.argv) == 2:
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from check_four_bounds import inspect
from check_five import jumps


def append(chain, ops, left, right):
    value = chain[left] + chain[right]
    assert value > chain[-1]
    chain.append(value)
    ops.append((left, right))
    return len(chain) - 1


def binary_prefix(u):
    chain, ops = [1], [()]
    for digit in bin(u)[3:]:
        last = len(chain)-1
        last = append(chain, ops, last, last)
        if digit == "1":
            append(chain, ops, last, 0)
    return chain, ops


def path_counts(ops):
    counts = [0] * len(ops)
    counts[-1] = 1
    for i in range(len(ops)-1, 0, -1):
        a, b = ops[i]
        counts[a] += counts[i]
        counts[b] += counts[i]
    return counts


def shorter_projections(chain, ops, t, r, s):
    iu = min(ops[t-1])
    p = t-2
    n0s = []
    for delete_second in (False, True):
        new, new_ops = [1], [()]
        index = {0: 0}
        for i in range(1, len(ops)):
            if i == t-1:
                index[i] = index[p]
            elif delete_second and i == s:
                index[i] = index[i-1]
            elif delete_second and i == r:
                half = append(new, new_ops, index[i-1], index[p])
                index[i] = append(new, new_ops, half, index[iu])
            else:
                a, b = ops[i]
                index[i] = append(new, new_ops, index[a], index[b])
        assert len(new) == len(chain)-1
        assert all(i-1 in pair for i, pair in enumerate(new_ops[1:], 1))
        n0s.append(new[-1])
    sc = path_counts(ops)
    assert n0s[0] == chain[-1]-chain[iu]*(sc[r]+sc[s])
    assert n0s[1] == chain[-1]-chain[t-1]*sc[s]
    return n0s


def boundary():
    chain, ops = binary_prefix(102)
    # The binary prefix happens to have 1,2,3,6,12,24,25,50,51,102.
    assert chain == [1, 2, 3, 6, 12, 24, 25, 50, 51, 102]
    u = len(chain)-1
    p = u
    for _ in range(3):
        p = append(chain, ops, p, p)
    b = append(chain, ops, p, u)
    t = append(chain, ops, p, p)
    r = append(chain, ops, t, b)
    v = append(chain, ops, r, t)
    for _ in range(7):
        v = append(chain, ops, v, v)
    s = append(chain, ops, v, b)
    assert inspect(chain, ops) == "remaining four-crossing pattern"
    assert shorter_projections(chain, ops, t, r, s) == [523056, 535296]
    assert (13158).bit_count() == 8 and chain[-1] == 536214
    return chain[-1]


def labelled_controls():
    tested = outstanding = 0
    for u_value in (3, 7, 15, 25, 51, 99, 102, 385, 417):
        for e in (2, 3, 4):
            for q in (1, 2, 3):
                for D in (0, 1, 3, 4, 6, 7):
                    for interior in (False, True):
                        for post in (False, True):
                            chain, ops = binary_prefix(u_value)
                            u = len(chain)-1
                            p = u
                            for _ in range(e):
                                p = append(chain, ops, p, p)
                            b = append(chain, ops, p, u)
                            t = append(chain, ops, p, p)
                            z = t
                            for _ in range(q-1):
                                z = append(chain, ops, z, z)
                            r = append(chain, ops, z, b)
                            v = append(chain, ops, r, z) if interior else r
                            for _ in range(D):
                                v = append(chain, ops, v, v)
                            s = append(chain, ops, v, b)
                            after = append(chain, ops, s, v) if post else s
                            if post or D in (1, 6):
                                after = append(chain, ops, after, after)
                                append(chain, ops, after, s)
                            sc = path_counts(ops)
                            assert sc[0] == chain[-1]
                            ratio = Fraction(sc[r], sc[s])
                            assert (1 << D) <= ratio <= (2 << D)
                            if not post:
                                assert ratio == 1 << D
                            shorter_projections(chain, ops, t, r, s)
                            tested += 1
                            if inspect(chain, ops) != "remaining four-crossing pattern":
                                continue
                            _, arcs = jumps(ops)
                            ordinary = [a for a in arcs if not a[0] < t <= a[1]]
                            c = sum(a[0] < r and t-1 < a[1] for a in ordinary)
                            w = next(w for j, i, w in arcs if j == t-1 and i == r)
                            j = c+w
                            assert j >= 1 and D >= j + (not post)
                            assert (1+Fraction(u_value, chain[p]))*(1+1/ratio) < Fraction(2 << j, (2 << j)-1)
                            outstanding += 1
    assert outstanding
    return tested, outstanding


def pure_controls():
    tests = high = 0
    for u in range(1, 260):
        k = u.bit_length()-1
        V = 1 << (u.bit_count()-1)  # ordinary binary star construction
        for q in range(2, 7):
            for e in range(1, 10):
                for D in range(e, 11):
                    if e > q and D-e > q:
                        continue
                    C = (1 << (q+e+D)) + ((1 << e)+1)*((1 << D)+1)
                    n = C*u
                    tests += 1
                    assert n.bit_count() <= (1 << (k+q+e+D+4-n.bit_length()))*V
                    if n.bit_length()-1 != k+q+e+D+1:
                        continue
                    high += 1
                    if 0 < D-e < q:
                        assert (((1 << D)+(1 << e)+1)*u).bit_length()-1 >= k+D+1
                    if e < q and e < D:
                        assert (((1 << (e+D))+(1 << D)+(1 << e))*u).bit_length()-1 >= k+e+D+1
                    if e == q or D-e == q:
                        powers = [q, q+e, q+D, q+e+D]
                        leaves = (powers[0], powers[2 if e == q else 1])
                        assert sum(leaves) == powers[3 if e == q else 2]
    u = 99*((1 << 60)+1)
    n = 665*u
    assert n == 75902587255791770730795 and n.bit_count() == 12
    assert u.bit_count() == 8 and (25*u).bit_count() <= 16
    return tests, high


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Projection boundary endpoint:", boundary())
    print("Labelled controls and outstanding before new tests:", *labelled_controls())
    print("Pure controls and upper-binade cases:", *pure_controls())
