"""Finite arithmetic and physical-construction controls for the two-side-input proof.

Run with Python 3.10+ and no options. All fixtures and suffixes are generated here.
"""
from collections import Counter
from itertools import combinations, product


def lg(n):
    return n.bit_length() - 1


def chain(parents):
    values = [1]
    for left, right in parents:
        values.append(values[left] + values[right])
        assert values[-1] > values[-2]
    return values


def suffix_rows(maximum=7):
    # A nonnegative instruction adds a previous right entry. -1 adds the saved value.
    def rec(program, injections):
        if injections == 2:
            yield program
        if len(program) == maximum:
            return
        if injections < 2:
            yield from rec(program + [-1], injections + 1)
        for p in range(len(program) + 1):
            yield from rec(program + [p], injections)
    yield from rec([], 0)


def trace(program):
    # Keep separate masses from the root and the two individual injections.
    values = [(1, 0, 0)]
    counts = [0, 0]
    injected_at = []
    for p in program:
        last = values[-1]
        if p < 0:
            slot = len(injected_at) + 1
            injected_at.append(last[0])
            values.append(tuple(z + (i == slot) for i, z in enumerate(last)))
        else:
            for t in range(2):
                counts[t] += last[t+1] == 0 or values[p][t+1] == 0
            values.append(tuple(x + y for x, y in zip(last, values[p])))
    r, f, g = values[-1]
    M = len(program) - 2
    for t, z in enumerate((f, g)):
        assert 0 < z and z * injected_at[t] <= r <= z << counts[t]
        # Removing zeros and copies must give a star chain for this component.
        seq = [1]
        for p, old, new in zip(program, values, values[1:]):
            u, v = old[t+1], new[t+1]
            if 0 < u < v:
                assert p >= 0 and v-u in seq and u == seq[-1]
                seq.append(v)
        assert seq[-1] == z and len(seq) - 1 == M-counts[t]
    return r, f, g, M, *counts, *injected_at


def verify(prefix, j, h, e, data):
    i = len(prefix)-1
    w, a, b = prefix[i], prefix[j], prefix[h]
    r, f, g, M, cf, cg, R1, R2 = data
    L = i + e + M + 7
    u = w+a+b
    P = (u+w) << e
    s = f+g
    n = 2*P*r + (P+u)*s
    B = (2*r+s)<<e
    C = B+s
    assert n == w*(B+C) + (a+b)*C
    def cap(steps, value):
        return 1 << (steps-lg(value))
    V = cap(i+M, w*r)
    assert (4*s <= 3*r) or R1 < 2 or R2 < 4
    for val, idx in ((w,i), (a,j), (b,h)):
        for coefficient, cost in ((r,M), (f,M-cf), (g,M-cg)):
            x = val*coefficient
            assert x.bit_count() <= cap(idx+cost,x) <= V
    coeff_r = [(w*r,e+2),(a*r,e+1),(b*r,e+1)]
    terms = coeff_r + [(v*z,shift) for z in (f,g) for v,shift in
                       ((w,e+1),(w,0),(a,e),(a,0),(b,e),(b,0))]
    assert n == sum(x<<d for x,d in terms)
    assert n.bit_count() <= sum(x.bit_count() for x,d in terms) <= 15*V
    if 3*(a+b) >= 2*w or 4*s > 3*r:
        return False
    assert lg(n) <= lg(w*r)+e+3 and 16*V <= cap(L,n)
    return True


def normal(h,beta,which,finish):
    prog = []
    def double(): prog.append(len(prog))
    for _ in range(h): double()
    prog.append(-1)
    for _ in range(beta): double()
    X = len(prog)
    prog.append(-1)
    V = len(prog)
    if which: prog.append(X)
    for k in finish: prog.append(V+k)
    return prog


def check_normal_form(prefix, a_index, b_index, e, h, m, has_return, parents):
    """Evaluate the physical endpoints and the F,Q certificate independently.

    parents indexes the entries from V onward, after the optional V+X return.
    Each entry is the side parent of a star addition to the preceding entry.
    """
    i = len(prefix) - 1
    w, a, b = prefix[-1], prefix[a_index], prefix[b_index]
    u = w + a + b
    P = (u + w) << e
    saved = P + u
    T = (P << (h + 1)) + saved
    X = T << m
    V = X + saved

    physical = [V]
    coordinates = [(1, 0)]
    Q_chain = [1]
    F_chain = [1]
    if has_return:
        physical.append(V + X)
        coordinates.append((1, 1))
        Q_chain.append(2)
    for j in parents:
        physical.append(physical[-1] + physical[j])
        F, H = coordinates[-1]
        side_F, side_H = coordinates[j]
        coordinates.append((F + side_F, H + side_H))
        Q_chain.append(Q_chain[-1] + Q_chain[j])
        # The equal F-coordinates at V and V+X are contracted to entry zero.
        F_j = max(0, j - 1) if has_return else j
        F_chain.append(F_chain[-1] + F_chain[F_j])
    for value, (F, H) in zip(physical, coordinates):
        assert value == F * V + H * X and 0 <= H <= F
    F, H = coordinates[-1]
    Q = F + H
    g = len(physical) - 1
    assert len(Q_chain) == g + 1 and len(F_chain) == g + 1 - has_return
    assert Q_chain[-1] == Q and F_chain[-1] == F
    assert F <= Q <= 2 * F

    # Independent binary path tracing, starting at 2P rather than at V,X.
    r, s1, s2, *_ = trace(normal(h, m, has_return, parents))
    s = s1 + s2
    assert r == Q << (h + m) and s == (Q << m) + F
    n = physical[-1]
    assert n == 2 * P * r + saved * s
    M = 1 << (i + g - lg(w * Q))
    terms = []
    for index in (i, a_index, b_index):
        v = prefix[index]
        for paths, steps in ((Q, g), (F, g - has_return)):
            cap = 1 << (index + steps - lg(v * paths))
            assert (v * paths).bit_count() <= cap <= M
        top = e + (index == i)
        terms.extend([((v * Q) << (top + h + m + 1)), ((v * Q) << (top + m)),
                      ((v * F) << top), ((v * Q) << m), v * F])
    assert len(terms) == 15 and sum(terms) == n
    assert n.bit_count() <= sum(x.bit_count() for x in terms) <= 15 * M

    D = e + h + m + 2
    L = i + D + 5 + g
    denominator = (w * Q) << D
    if 3 * (a + b) < 2 * w:
        assert 4 * s <= 3 * r
        assert 96 * n < 191 * denominator
        assert lg(n) <= D + lg(w * Q) + 1
        assert 16 * M <= 1 << (L - lg(n))
    return n, 15 * M, 1 << (L - lg(n)), F < Q < 2 * F


def witness():
    prefix = [1,2,4,5,8,13,26,52,104,208,213,426,852,1704]
    ops = [(0,0),(1,1),(2,0),(2,2),(4,3),(5,5),(6,6),(7,7),
           (8,8),(9,3),(10,10),(11,11),(12,12)]
    assert chain(ops)==prefix
    a,b=213,13
    ops.extend([(13,5),(14,10),(15,13)])
    for _ in range(5): ops.append((len(ops),len(ops)))
    p=len(ops)
    ops.extend([(p,15),(p,p)])
    program=normal(2,9,False,())
    for z in program: ops.append((len(ops),p+1 if z<0 else p+2+z))
    A=chain(ops)
    assert len(A)==37 and A[-1]==536961482
    holes=[i for i,pair in enumerate(ops,1) if i-1 not in pair]
    assert len(holes)==2 and all(A[i]-A[i-1] not in A[:i] for i in holes)
    assert all(sum(x<i for pair in ops[i-1:] for x in pair)==4 for i in holes)
    live={len(ops)}
    for idx in reversed(range(1,len(A))):
        if idx in live: live.update(ops[idx-1])
    assert len(live)==len(A)
    data=trace(program)
    r,f,g,*_=data
    s=f+g
    B=(2*r+s)<<5
    C=B+s
    n=A[-1]
    k=lg(n)
    K=1<<k
    assert a*(8*(B+C)+C)==535037469 < K and b*C==1924013
    for small in (b*C,A[15]*s):
        assert n-small<K and small.bit_count()>k-lg(small)
    assert ((a+b)*C)<<4<K
    i,j,h=13,10,5
    T=len(ops)-i-3
    def cap(steps,z): return 1<<(steps-lg(z))
    wh=cap(i+T+1,prefix[-1]*(B+C))
    assert wh+cap(j+T,a*C)+cap(h+T,b*C)==160
    assert wh+cap(j+T+1,(a+b)*C)==192
    assert 1<<(len(ops)-k)==128 and verify(prefix,j,h,5,data)
    assert check_normal_form(prefix, j, h, 5, 2, 9, False, ())[:3] == (536961482, 120, 128)
    return n


def check_rewrites():
    count=0
    for u in range(1,8):
        for P in range(3*u+1,5*u+5):
            saved=P+u
            # With h=0 and beta >= 1 the only old values needed after T are T,saved.
            original=[P,saved,2*P,2*P+saved]
            changed=[P,saved,saved+P,saved+P+P]
            assert sorted(changed)==changed and original[1::2]==changed[1::2]
            for beta in range(1,6):
                for return_ in (0,1):
                    for prog in ((0,1,0),(0,0,2),(0,1,2)):
                        for source in (original,changed):
                            T=source[-1]
                            X=T<<beta
                            right=[X+source[1]]
                            if return_: right.append(right[-1]+X)
                            for k in prog: right.append(right[-1]+right[k])
                            if source is original: expected=right
                            else: assert expected==right
                        count+=1
    return count


def main():
    prefixes=[chain(p) for p in (
        [(0,0),(1,1),(2,0),(2,2),(4,3),(5,5),(6,6)],
        [(0,0),(1,1),(2,0),(2,2),(4,3),(5,4),(6,5)],
        [(0,0),(1,0),(2,0),(3,0),(3,3),(5,4),(6,5),(7,7)],
    )]
    unique={trace(s) for s in suffix_rows(7)}
    counts=Counter()
    for prefix in prefixes:
        for h,j in combinations(range(len(prefix)-1),2):
            for e,data in product((1,2,6),unique):
                counts['general input rows']+=1
                if verify(prefix,j,h,e,data):
                    counts['lemma rows']+=1
                    if prefix[-1] != prefix[j]<<(len(prefix)-1-j): counts['nonpure lemma rows']+=1
    for h,beta,ret in product((1,2,3), (1,2,4), (False,True)):
        for finish in ((),(0,),(0,0,1),(0,1,0,2),(0,0,0,0,0)):
            data=trace(normal(h,beta,ret,finish))
            r,f,g,*_=data
            assert 4*(f+g)<=3*r
            counts['normalized suffixes']+=1
            for prefix in prefixes:
                for b_index, a_index in combinations(range(len(prefix)-1), 2):
                    for e in (1, 3, 6):
                        result = check_normal_form(prefix, a_index, b_index, e, h, beta, ret, finish)
                        counts['direct F,Q projection rows'] += 1
                        if result[3]:
                            counts['direct rows with F < Q < 2F'] += 1
                        if 3*(prefix[a_index]+prefix[b_index]) < 2*prefix[-1]:
                            counts['direct 191/96 and 16M rows'] += 1
    assert counts['direct rows with F < Q < 2F'] > 0
    print(dict(counts))
    print('right-boundary rewrite controls',check_rewrites())
    print('labelled old-certificate survivor verified',witness())


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled.')
    main()
