"""Exact checks of scalar projections at a clean middle hole. Python 3.10+.

All gates are parent-labelled. Indices start at 0. The small enumeration and
examples stress the proof; the finite tests are not used to infer it.
"""
from collections import Counter
from itertools import combinations, product
from random import Random


def read(gates):
    values = [1]
    for k, (a, b) in enumerate(gates, 1):
        assert 0 <= a < k and 0 <= b < k
        new = values[a] + values[b]
        assert new > values[-1]
        values.append(new)
    return values


def sites(gates):
    return [k for k, parents in enumerate(gates, 1) if k - 1 not in parents]


def live(gates):
    used = {len(gates)}
    for k in range(len(gates), 0, -1):
        if k in used:
            used.update(gates[k - 1])
    return len(used) == len(gates) + 1


def budget(m, y):
    e = m - y.bit_length() + 1
    assert e >= 0
    return 1 << e


def replace(gates, r, i, unique):
    # Expand the sole use of z, or exchange the addition at an empty link.
    shifted = {0: 0}
    out = []

    def write(a, b):
        out.append((a, b))
        return len(out)

    for k, (a, b) in enumerate(gates, 1):
        if unique and k == r - 1:
            continue
        if unique and k == i:
            a, b = gates[r - 2]
            shifted[k] = write(write(shifted[k-1], shifted[a]), shifted[b])
        elif not unique and k == r:
            shifted[k] = write(write(shifted[r-1], shifted[a]), shifted[b])
        elif not unique and k == i:
            shifted[k] = shifted[k-1]
        else:
            shifted[k] = write(shifted[a], shifted[b])
    assert len(gates) == len(out) and len(sites(out)) <= 2
    assert read(out)[-1] == read(gates)[-1]


def audit(gates, counters):
    original = read(gates)
    assert live(gates)
    first, r, last = sites(gates)
    assert first <= r-2 and max(gates[r-1]) == r-2
    source = {}
    for k in range(r+1, len(original)):
        a, b = gates[k-1]
        if min(a,b) < r:
            assert max(a,b) == k-1 and k < last
            source[k] = min(a,b)
    z = r-1
    uses = [k for k,j in source.items() if j == z]
    assert uses
    h = len(gates)-1-len(source)

    def replay(seed, j=None, second=None):
        """Build an actual addition circuit after contracting each copy/zero."""
        # A seed starts at the endpoint of a physical prefix (or at unit 1).
        ops = list(gates[:j]) if j is not None else []
        values = original[:j+1] if j is not None else [1]
        value_to_index = {v:k for k,v in enumerate(values)}
        prev = [0] * (r+1)
        prev[r] = values[-1] if seed == r else 0
        omitted = set()
        for k in range(r+1, len(original)):
            if k == seed:
                v = values[-1]
            elif k == second:
                a, b = prev[k-1], original[source[k]]
                v = a+b
                ops.append((value_to_index[a],value_to_index[b]))
                assert v > values[-1]
                value_to_index[v] = len(values)
                values.append(v)
            elif k in source:
                v = prev[k-1]
            else:
                a,b = (prev[l] for l in gates[k-1])
                v = a+b
                if a == 0 or b == 0:
                    omitted.add(k)
                    assert v == 0 or v == values[-1]
                else:
                    assert v > values[-1]
                    ops.append((value_to_index[a],value_to_index[b]))
                    value_to_index[v] = len(values)
                    values.append(v)
            prev.append(v)
        assert read(ops) == values and len(sites(ops)) <= 2
        assert values[-1] == prev[-1]
        return prev, omitted, len(ops)

    cv, none, internal = replay(r)
    assert not none
    C = cv[-1]
    A = original[z]*C
    K = 1 << (A.bit_length()-1)
    D = budget(h,A)
    M = original[r]*C
    limit = budget(len(gates), original[-1])
    assert original[-1].bit_count() <= limit
    assert h == r-1+internal
    # M construction deletes the skipped vertex and uses the full circuit.
    core = list(gates[:r-2]) + [gates[r-1]]
    assert read(core)[-1] == original[r] and len(sites(core)) <= 1
    assert A < M < 2*A
    initial = budget(h,M)
    singles = {}
    weighted = {}
    Tvals = {}
    rewrite = False
    for i,j in source.items():
        tv, omitted, ell = replay(i,j)
        y = tv[-1]
        T = y // original[j]
        assert y == T*original[j] and y.bit_count() <= budget(ell,y)
        w = sum(gates[k-1] == (k-1,k-1) for k in range(r+1,i))
        c = r-1-j+len(omitted)-w
        assert (T<<w) <= C <= (T<<len(omitted))
        Q = y << w
        assert Q <= A <= Q << c
        assert budget(h-c,Q) == budget(ell,y) <= D
        Tvals[i] = T
        weighted[i] = y
        singles[i] = budget(ell,y)
        if c == w == 0:
            replace(gates,r,i,False)
            rewrite = True
            counters['empty exchanges'] += 1
    if len(uses) == 1:
        replace(gates,r,uses[0],True)
        rewrite = True
        counters['unique exchanges'] += 1
    assert M + sum(weighted.values()) == original[-1]
    best = initial + sum(singles.values())
    for i,k in combinations(source,2):
        if source[i] < source[k]:
            continue
        pair, _, ell = replay(i,source[i],k)
        assert pair[-1] == weighted[i]+weighted[k]
        paircap = budget(ell,pair[-1])
        if weighted[i] == weighted[k]:
            paircap = min(paircap,singles[i],singles[k])
        best = min(best, initial+sum(singles.values())-singles[i]-singles[k]+paircap)
        counters['nested pairs'] += 1
    counters['circuits'] += 1
    counters['k='+str(2+len(source))] += 1
    counters['first at p' if first == r-2 else 'first before p'] += 1
    if rewrite or best <= limit:
        return None
    assert len(source) == len(uses) == 2 and 3*K < 2*original[r-2]*C
    p = r-2
    v = min(gates[z-1])
    expanded = initial
    for i in uses:
        for parent in (p, v):
            term,_,ell = replay(i,parent)
            assert term[-1] == original[parent]*Tvals[i]
            expanded += budget(ell,term[-1])
    if expanded <= limit:
        return None
    assert gates[r-1] == (p,p) and gates[p-1] == (p-1,p-1)
    assert 4*original[p] > (3*original[v]) << (p-v)
    i1,i = uses
    B = cv[i]
    m = i-r-2
    assert B == 1 << m
    for k in range(r+1,i):
        if k == i1:
            continue
        assert gates[k-1] == (k-1,k-1) or (k == i1+1 and set(gates[k-1]) == {k-1,k-2})
    returns = [(k,j) for k in range(i+1,len(original)) for j in gates[k-1] if j<i]
    assert len(returns) <= 1
    if returns:
        assert returns[0][0] == i+1
        assert returns[0][1] == i-1 or (i == i1+1 and returns[0][1] == i-2)
    kind = 'return' if returns else 'serial'
    counters[kind+' after all caps'] += 1
    return kind, original[-1], original[p],original[v], best,expanded,limit


def prefix_family():
    """Every one-hole labelled prefix through length 5. Liveness is checked
    after the remaining gates have been added.
    """
    def visit(g, vals, holes):
        if len(g) == 5:
            if holes == 1:
                yield g
            return
        k = len(vals)-1
        for a in range(k+1):
            for b in range(a+1):
                h = holes + (a != k)
                value = vals[a]+vals[b]
                if h <= 1 and value > vals[-1]:
                    yield from visit(g+[(a,b)],vals+[value],h)
    yield from visit([],[1],0)


def append(g, j):
    g.append((len(g),j))


def tail(g, t, e, m, extra):
    # w=last, u=w+t, U=u+w, P=2^e U, S=P+u, then 2P.
    w = len(g)
    append(g,t)
    u = len(g)
    append(g,w)
    for _ in range(e):
        append(g,len(g))
    p = len(g)
    append(g,u)
    saved = len(g)
    g.append((p,p))
    append(g,len(g))
    append(g,saved)
    for _ in range(m):
        append(g,len(g))
    append(g,saved)
    v = len(g)
    for pos in extra:
        append(g,v+pos)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    counters = Counter()
    allprefix = list(prefix_family())
    rng = Random(12082026)
    for prefix in allprefix:
        for b,num in product((0,1,2),(1,2,3)):
            g = list(prefix)
            for _ in range(b):
                append(g,len(g))
            p = len(g)
            v = rng.randrange(p-1)
            append(g,v)
            z = len(g)
            g.append((p,rng.randint(v+1,p)))
            for _ in range(num):
                for _ in range(rng.randrange(3)):
                    append(g,len(g))
                append(g,z)
                if rng.randrange(2):
                    append(g,rng.randrange(p))
            e, m = rng.randrange(1,4), rng.randrange(1,5)
            tail(g,rng.randrange(len(g)),e,m,())
            if live(g):
                audit(g,counters)
    # Three-site controls with an independently varied spectator first hole
    # and an exact fork with two uses of its saved value.
    hard = {}
    seedops = [(0,0),(1,0),(1,1),(3,2)]  # 1,2,3,4,7
    for trial in range(40000):
        g = list(seedops)
        v = rng.choice((len(g),len(g)-1))
        jump = rng.randrange(2,8)
        for _ in range(jump):
            append(g,len(g))
        p = len(g)
        append(g,v)
        z = len(g)
        g.append((p,p))
        for _ in range(rng.randrange(4)):
            append(g,len(g))
        append(g,z)
        for _ in range(rng.randrange(1,8)):
            append(g,len(g))
        append(g,z)
        ret = rng.randrange(2)
        if ret:
            append(g,len(g)-1)
        w = len(g)
        if ret:
            append(g,w-1)
        else:
            append(g,len(g))
        # The no-return example has no remaining index below its second use.
        terminal_return = rng.randrange(2)
        extra = ([-1] if terminal_return else []) + [
            rng.randrange(k+1+terminal_return) for k in range(rng.randrange(7))]
        tail(g,len(g)-1,rng.randrange(1,5),rng.randrange(1,8),extra)
        if live(g):
            result = audit(g,counters)
            if result:
                key = result[0] + (' using first-hole value' if v == 3 else '')
                if key not in hard or len(g) < len(hard[key][0]):
                    hard[key] = g,result
    print('Length-five prefix labels:',len(allprefix))
    print('Deterministic circuit counts:',dict(sorted(counters.items())))
    for kind,(g,result) in sorted(hard.items()):
        print(kind, 'result:',result)
        print('values:',read(g))
        print('parents:',g)
    assert 'return' in hard and 'serial' in hard


if __name__ == '__main__':
    main()
