"""Exact arithmetic controls for the three-addition window lemma."""
from itertools import product
from suffix_layers import endpoint_circuit, propagate, physical_cap


def check(ops, c, k):
    values = propagate(ops, [1])
    length = len(ops) - 1
    holes = [s for s in range(1, len(ops)) if s-1 not in ops[s]]
    first, last = holes
    x = values[c]
    assert c <= max(ops[first]) < first <= k < last
    assert k-c >= 3 and values[k] <= 2*x
    basis = [frozenset() for _ in range(c+1)]
    increments = []
    for s in range(c+1, k+1):
        p, q = sorted(ops[s], reverse=True)
        assert p >= c and q <= c
        increments.append(q)
        basis.append(basis[p] | {s})
        assert x+sum(values[increments[t-c-1]] for t in basis[s]) == values[s]
    base = propagate(ops, values[:c+1] + [x]*(k-c))
    n = values[-1]
    allowance = physical_cap(n, length)
    assert n <= 2*base[-1]
    seq = values[:c+1] + base[k+1:]
    for b in range(c+1, len(seq)):
        a = b+k-c
        assert seq[b] > seq[b-1]
        if a == last:
            assert seq[b] % 2 == 0 and seq[b]//2 in seq[:b]
        else:
            assert seq[b]-seq[b-1] in seq[:b]
    total, caps = base[-1], [physical_cap(base[-1], length-k+c)]
    for s,l in enumerate(increments, c+1):
        proj = propagate(ops, [int(s in active) for active in basis])
        if not proj[-1]:
            continue
        H = 0
        seq = [1]
        for t in range(k+1, len(proj)):
            a,b = ops[t]
            if min(proj[a],proj[b]) == 0:
                H += 1
            else:
                assert proj[t] > seq[-1]
                assert proj[a] in seq and proj[b] in seq
                if t != last:
                    assert seq[-1] in (proj[a],proj[b])
                seq.append(proj[t])
        assert seq[-1] == proj[-1] and len(seq)-1 == length-k-H
        term = values[l]*proj[-1]
        assert n <= term << (1+c-l+H)
        total += term
        caps.append(physical_cap(term, l+length-k-H))
    assert total == n and all((v << (k-c-1)) <= allowance for v in caps)
    assert sum(caps) <= allowance
    return n, caps, allowance


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    count = 0
    # After x, both z and R use p, with different second operands.
    for d in (3,5,11):
        powers = [(a,a) for a in range(d)]
        for off in (0,1):
            prefix = powers+[(d,off),(d+1,off),(d+1,d-1)]
            R = len(prefix)
            prefix += [(R,R-1),(R+1,R-1)]
            for t,e,h,m,ret in product((d+1,R-1,R,R+1),(1,2),(1,2),(1,3),(False,True)):
                ops = endpoint_circuit(prefix,t,e,h,m,ret,(0,1))
                check(ops,d,R)
                count += 1
    print("Verified labelled windows:",count)
