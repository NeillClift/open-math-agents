"""Exact replay controls for descent.md. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import product


def pop(x):
    return x.bit_count()


def lam(x):
    return x.bit_length() - 1


def rows(blocks):
    a, b, c, e = 2, 1, 1, 1
    for d in reversed(blocks):
        if d == 0:
            a, b, c, e = a+b, a, c+e, c
        else:
            a, b = (a << d) + b, (a << (d - 1)) + b
            c, e = (c << d) + e, (c << (d - 1)) + e
    return a, b, c, e


def replay(x, y, blocks, check_star=False):
    raw = []
    for d in blocks:
        t = x + y
        if d == 0:
            raw.append(t)
            x, y = t, x
            continue
        raw.extend((t, t + x))
        for _ in range(d - 1):
            raw.append(2 * raw[-1])
        x, y = raw[-1], t
    raw.extend((x + y, 2*x + y))
    if check_star:
        chain = [1]
        for u in raw:
            if u == chain[-1]:
                continue
            assert u > chain[-1] and u-chain[-1] in chain
            chain.append(u)
        return raw[-1], raw[-2], len(chain)-1
    return raw[-1], raw[-2]


def check_rows():
    count = 0
    for depth in range(5):
        for blocks in product((0,2,3,4,5), repeat=depth):
            a,b,c,e = rows(blocks)
            assert a <= 2*b and 3*b <= 2*a
            assert c <= a <= 2*c and e <= b <= 2*e
            s = sum(d+1 for d in blocks)
            for x,y in ((1,0),(0,1),(133,87),(2129,1069)):
                assert replay(x,y,blocks) == (a*x+b*y,c*x+e*y)
            if blocks:
                assert replay(1,0,blocks,True) == (a,c,s+1)
                assert replay(0,1,blocks,True) == (b,e,s)
            count += 1
    return count


def project_terminal(U,u,e,h,m,returns,extra):
    P = U << e
    S = P+u
    X = ((P << (h+1)) + S) << m
    V = X+S
    values, pairs = [V],[(1,0)]
    if returns:
        values.append(V+X)
        pairs.append((1,1))
    for choice in extra:
        k=choice%len(values)
        values.append(values[-1]+values[k])
        f1,h1 = pairs[-1]
        f2,h2 = pairs[k]
        pairs.append((f1+f2,h1+h2))
    F,H=pairs[-1]
    Q=F+H
    n=values[-1]
    assert n==(U << (e+h+m+1))*Q + (S << m)*Q + S*F
    assert n==(U << (e+h+m+1))*Q + (U << (e+m))*Q + (U << e)*F + (u << m)*Q + u*F
    if h == 1:
        assert n==(5*U*Q << (e+m))+(U*F << e)+(u*Q << m)+u*F
    return n,F,Q


def check_labelled():
    # The prefix contains a genuine earlier hole at 16=8+8.
    prefix = [1,2,4,8,9,16,32,64,128,256,265,530,1060,1069,2129]
    x,y = prefix[-1],prefix[-2]
    count=0
    for blocks in [(),(2,),(3,2),(4,3,2),(0,0),(0,2,0)]:
        U,u = replay(x,y,blocks)
        i=len(prefix)-1+sum(d+1 for d in blocks)
        for e,h,m,r in product(range(1,5),range(1,5),range(1,6),range(2)):
            for extra in [(),(1,1,0,3,3)]:
                n,F,Q=project_terminal(U,u,e,h,m,r,extra)
                L=i+e+h+m+6+r+len(extra)
                assert pop(n)<=1<<(L-lam(n))
                if h==1:
                    K=1<<(lam(n)-(e+h+m+2))
                    Y=Fraction(1<<(i+r+len(extra)),K)
                    if 3*K<2*U*Q and 5*U*Q<8*K and F<Q and U*F>=K:
                        assert all(pop(term)<=cap*Y for term,cap in
                                   [(5*U*Q,8),(U*F,2),(u*Q,4),(u*F,2)])
                count+=1
    # One earlier missing site: 1,2,3,4=2+2,7=4+3,14,17=14+3,24=17+7.
    # At the return make V+X; the following gate adds V.
    n,F,Q=project_terminal(65,41,1,1,2,True,(0,))
    K=1<<(lam(n)-6)
    Y=Fraction(1<<(7+2),K)
    assert (F,Q,K)==(2,3,128) and 3*K<2*65*Q and 5*65*Q<8*K and 65*F>=K
    assert all(pop(term)<=cap*Y for term,cap in
               [(5*65*Q,8),(65*F,2),(41*Q,4),(41*F,2)])
    return count


def check_arithmetic():
    # Normalize K, Q and Y to one. For the scalar ratio comparisons only K/Q
    # matters. Probe both sides of every critical threshold with exact rationals.
    out=Counter()
    for blocks in [(),(2,),(3,),(2,2),(4,2,3),(4,2,4,3)]:
        A,B,C,E=rows(blocks)
        for h in (2,3,4):
            high=2-Fraction(1,1<<h)
            for d in range(h,h+4):
                two=1<<d
                J=(two//2)*A+B
                for v_to_z in [Fraction(a,b) for a,b in [(1,2),(1,4),(1,9),(1,31),(1,65),(1,129),(2,3),(5,7)]]:
                    # z is a convenient unit, y=z+v, x=2^(d-1)(z+y).
                    z,y=Fraction(1),1+v_to_z
                    x=two*(z+y)/2
                    U=A*x+B*y
                    for K0 in (U/high,two*B*y,J*y):
                        for K in (K0,K0*Fraction(999,1000),K0*Fraction(1001,1000)):
                            if U<=high*K:continue
                            assert A*x>K
                            if two*B*y>=K:
                                out["earlier coordinate certifies"]+=1
                                continue
                            assert x/(two*y)>(high-Fraction(1,two))*B/A>=Fraction(3,4)
                            assert two*A*z>K and 2*two*B*z>K
                            if J*y>=K:
                                out["combined coefficient certifies"]+=1
                                continue
                            assert z/y>(high-1)*J/(two*A//2)
                            assert v_to_z<Fraction(1,(1<<h)-1)
                            for gap in range(2,12):
                                assert Fraction(10*(gap+1),1<<(gap-1))<=15
                            out["next pair or long spine"]+=1
    assert min(out.values())>0 and len(out)==3
    return dict(out)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay")
    print("Projected pairs:", check_rows())
    print("Labelled endpoint checks:", check_labelled())
    print("Boundary comparisons:", check_arithmetic())
