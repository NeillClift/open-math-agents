"""Check every six-crossing decision with exact rationals on live fixed parent DAGs."""
from fractions import Fraction as Q
from collections import Counter
import argparse

from cover import floor_log


def decide(v, ops, t, crossing):
    d = [0]
    jumps = []
    for i, (j, k) in enumerate(ops[1:], 1):
        d.append(d[-1] + (j == k == i-1))
        for b in (j, k):
            if b < i-1:
                jumps.append((b, i, d[i]-d[b]))
    H = [z for z in jumps if not z[0] < t <= z[1]]

    def mass(arcs):
        E = [Q(1)]
        for i in range(1, len(v)):
            E.append(E[-1] + sum((E[b] / (1 << w) for b, e, w in arcs if e == i), Q(0)))
        return E[-1]

    def link(j, i):
        return [z for z in H if z[1] <= j or i <= z[0]]

    def p2(i):
        return Q(2)**i

    A = mass(H)
    B = Q(v[-1], 1 << d[-1])
    g = floor_log(A)
    a = A / p2(g)
    h = len(H)
    delta = floor_log(B)-g
    assert delta <= 3
    raw = {}
    for j, i in crossing:
        L = link(j, i)
        P = mass(L)
        w = d[i]-d[j]
        c = h-len(L)
        raw[i, j] = (p2(-w)*P/p2(g), p2(g-floor_log(P)-c), c, w, P)
    assert sum(raw[i,j][0] for j,i in crossing) == B/p2(g)
    for y,u,c,w,P in raw.values():
        assert 0<u<=1 and 0<y<2
    if delta <= 2:
        return "coarse"
    p = max(ops[t])
    m = t-1-p
    M = A * Q(v[t],v[t-1])
    u0 = p2(1-m+g-floor_log(M))
    assert sum(raw[i,j][0] for j,i in crossing if i==t) == M/p2(g)
    later = [(j,i,*raw[i,j]) for j,i in crossing if i>t]
    assert len(later)==4 and u0<=1
    if u0+sum(u for j,i,y,u,c,w,P in later)<=4:
        return "mandatory pair"
    full = [(j,i,y,u,c,w,P) for j,i,y,u,c,w,P in later if c==0]
    if len({w for j,i,y,u,c,w,P in full})<len(full):
        return "identical full pair"
    assert M/p2(g)>=2 and all(u==1 for j,i,y,u,c,w,P in later)
    assert full and all(j==t-1 for j,i,y,u,c,w,P in full)
    assert all(j==t-1 or j<p for j,i,y,u,c,w,P in later)
    top = sorted((i,y,u,c,w,P) for j,i,y,u,c,w,P in later if j==t-1)
    assert top and top[0][3]==0
    if len(top)==1:
        r = top[0][0]
        sides = [v[i]-v[i-1] for i in range(p+1,t)]
        assert all(s in v[:p+1] for s in sides)
        new = list(v[:p+1])+list(v[t:r])
        for s in [v[p]]+sides:
            new.append(new[-1]+s)
        assert new[-1]==v[r]
        new.extend(v[r+1:])
        assert len(new)==len(v) and all(new[i]-new[i-1] in new[:i] for i in range(1,len(new)))
        return "exchange"
    w = top[0][4]
    for i,y,u,c,wi,P in top[1:]:
        assert wi>=w
        polynomial = mass(H+[(t,i,wi-w)])
        assert polynomial==A+p2(wi-w)**-1*P
        if polynomial>=p2(g+1):
            return "same lower endpoint"
    raise AssertionError(("six-crossing residual",v,ops))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (omit -O).")
    ap=argparse.ArgumentParser()
    ap.add_argument("--depth",type=int,default=9)
    args=ap.parse_args()
    from check_spines import generated
    tally=Counter()
    for v,ops in generated(args.depth):
        holes=[i for i,p in enumerate(ops[1:],1) if i-1 not in p]
        if len(holes)!=1:
            continue
        t=holes[0]
        crossing=[(j,i) for i,p in enumerate(ops[1:],1) for j in p if j<t<=i and j<i-1]
        if len(crossing)==6:
            tally[decide(v,ops,t,crossing)]+=1
    print("depth",args.depth,"total",sum(tally.values()),dict(tally))
    if args.depth == 9:
        assert tally == {"coarse": 41275, "mandatory pair": 588, "identical full pair": 22}
