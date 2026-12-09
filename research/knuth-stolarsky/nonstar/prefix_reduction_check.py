"""Check the one-side growth restrictions on short parent-labelled prefixes."""
from collections import Counter
from itertools import product


def projected_test(a, j, e, h, m, F, Q):
    i = len(a) - 1
    w, t = a[i], a[j]
    d = i-j
    U, u = 2*w+t, w+t
    S = (U << e) + u
    D = e+h+m+2
    r, s = Q << (h+m), (Q << m)+F
    n = (U << (e+1))*r + S*s
    k = n.bit_length()-1-D
    assert k >= 0
    K = 1 << k
    assert U*Q > K
    # Result Y has exponent i+g-k. Only the ratios to Y are needed.
    if (S*s) >= (K << (e+m+1)):
        return "two terms", n
    assert U*Q*(1 << h) > ((2 << h)-1)*K
    assert 2*w*Q>K
    if ((t*Q) << d) >= K:
        return "ten terms", n
    assert (t << (d-1)) < w <= (t << d)
    assert w*(1 << (h+d+1)) > ((2 << (h+d))-(1 << h)-(1 << d))*(t << d)
    nd = [x for x in range(j+2,i+1) if a[x]!=2*a[x-1]]
    if d>=2:
        assert 8*w>5*(t<<d) and len(nd)<=1
    if h>=2 and d>=2:
        assert 4*w>3*(t<<d) and not nd
    return "survives", n


def check_two_increments():
    count=Counter()
    earlier=[1,2,4,5,8,13,26,52,104,208,213,426]
    l=len(earlier)-1
    y=earlier[l]
    for p,q in product(range(l),repeat=2):
        z=earlier[p]+earlier[q]
        if z>=y or p==q:
            continue
        t=y+z
        for d,e,h,m,(F,Q,g) in product((2,3,5),(1,3),(1,2,4),(1,5),((1,1,0),(1,2,1),(2,3,2),(5,8,4))):
            w=(t+y) << (d-1)
            U,u=2*w+t,w+t
            D=e+h+m+2
            r,s=Q << (h+m),(Q<<m)+F
            B=(2*r+s)<<e
            C=B+s
            G=B+C
            J,Jp=(G<<d)+C,(G<<(d-1))+C
            n=w*G+t*C
            k=n.bit_length()-1-D
            K=1<<k
            L=l+2+d+D+4+g
            budget=1<<(L-k-D)
            assert y*J+z*Jp==n
            if 2*U*Q<=3*K:
                continue
            delta=l-max(p,q)
            if (z*Jp)<<(delta+1)>=1<<(k+D):
                a=1<<(L-2-(y*J).bit_length()+1)
                b=1<<(L-delta-2-(z*Jp).bit_length()+1)
                assert a+b<=budget
                count["grouped"]+=1
            else:
                assert 3*((1<<d)+1)*z < ((2<<d)+1)*y
                assert U<3*(y<<d) and y*Q<<(d+1)>K
                My=1<<(l+g-(y*Q).bit_length()+1)
                assert n.bit_count()<=30*My and 32*My<=budget
                count["shift"]+=1
    assert all(count[key] for key in ("grouped","shift"))
    print("Two increments", dict(count))


def main():
    # Exhaustive strictly increasing value chains through six additions.
    count=Counter()
    def go(a, depth):
        if depth:
            for z in sorted({x+y for x in a for y in a if x+y>a[-1]}):
                go(a+[z], depth-1)
        else:
            for j,e,h,m,(F,Q) in product(range(len(a)-1),(1,3),(1,2,4),(1,3),((1,1),(1,2),(2,3))):
                status,n=projected_test(a,j,e,h,m,F,Q)
                count[status]+=1
    go([1],6)
    print(dict(count))
    p=[1,2,4,5,8,13,26,52,104,208,213]
    assert projected_test(p,6,3,2,5,1,1)==("ten terms",1052911)
    assert projected_test(p+[421,842],10,3,2,7,1,1)==("survives",17634023)
    print("Verified the 1052911 and 17634023 examples.")
    check_two_increments()


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
