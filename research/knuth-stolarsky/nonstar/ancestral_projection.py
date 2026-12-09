"""Replay the ancestral-cut population certificate for the normalized one-side case.

Uses only Python's standard library. Run with assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import product


def log2_floor(x):
    return x.bit_length()-1


def cap(value, length):
    return 1 << (length-log2_floor(value))


def uniform_binary_budget(w,t,i):
    """Common budget for every normalized suffix, in units of 2^(g−lambda(Q))."""
    u,U=w+t,2*w+t
    mass=22*U+3*u
    # Ceiling log2(mass/16) equals ceiling log2(mass) minus four.
    exp=(mass-1).bit_length()-4
    return 3*U.bit_count()+2*u.bit_count(), 1<<(i+5-exp)


@lru_cache(maxsize=None)
def star_length(odd):
    """Explicit binary construction; improve small odd factors by exact star search."""
    upper = log2_floor(odd) + odd.bit_count()-1
    if odd <= 1 or odd > 255:
        return upper
    def search(chain,left):
        top = chain[-1]
        if top == odd:
            return True
        if top<<left < odd or left == 0:
            return False
        return any(search(chain+[top+x],left-1) for x in reversed(chain) if top+x<=odd)
    for depth in range((odd-1).bit_length(),upper):
        if search([1],depth):
            return depth
    return upper


def label_prefix(labels):
    values = [1]
    for p,q in labels:
        next_value = values[p]+values[q]
        assert next_value > values[-1]
        values.append(next_value)
    return values


def all_cuts(labels,include_earlier=False):
    """At each cut k through w, express w,t,u,U in earlier values independently."""
    values = label_prefix(labels)
    holes = [k for k,(p,q) in enumerate(labels,1) if k-1 not in (p,q)]
    assert len(holes) <= 1
    i = len(labels)-2
    cuts = []
    start = holes[0] if holes and not include_earlier else 0
    for k in range(start,i+1):
        rows = [tuple(int(a==b) for b in range(k+1)) for a in range(k+1)]
        for p,q in labels[k:]:
            rows.append(tuple(x+y for x,y in zip(rows[p],rows[q])))
        for ix in (i+1,i+2):
            assert sum(rows[ix][j]*values[j] for j in range(k+1)) == values[ix]
        cuts.append((k,rows[-2],rows[-1]))
    return values,cuts


def certificate(prefix,j,e,h,m,echo,tail,include_earlier=False):
    i=len(prefix)
    labels=prefix+[(i,j),(i+1,i)]
    values,cuts=all_cuts(labels,include_earlier)
    w,t,u,U=values[i],values[j],values[-2],values[-1]
    S=(U<<e)+u
    pairs=[(1,0)]
    if echo: pairs.append((1,1))
    for ix in tail:
        a,b=pairs[-1]
        c,d=pairs[ix]
        pairs.append((a+c,b+d))
    F,H = pairs[-1]
    Q = F+H
    g=len(pairs)-1
    r=Q<<(h+m)
    s=(Q<<m)+F
    B=(2*r+s)<<e
    C=B+s
    n=U*B+u*s
    L=i+e+h+m+g+6
    budget=cap(n,L)
    def projected(base,base_index,beta,gamma,f,saving):
        # base=beta*U+gamma*u, and f is either Q or F.
        assert base==beta*U+gamma*u
        direct=cap(base*f,base_index+g-saving)
        best = direct,None
        for k,ur,Ur in cuts:
            subtotal=0
            for idx,(x,y) in enumerate(zip(ur,Ur)):
                c=beta*y+gamma*x
                if c==0:continue
                odd=c//(c&-c)
                v=values[idx]
                star=cap(odd*v*f,idx+star_length(odd)+g-saving)
                shifted=c.bit_count()*cap(v*f,idx+g-saving)
                subtotal+=min(star,shifted)
            if subtotal<best[0]:best=subtotal,k
        assert (base*f).bit_count()<=best[0]
        return best
    Uq=projected(U,i+2,1,0,Q,0)
    results=[Uq]
    for f,saving in ((Q,0),(F,int(echo))):
        s0=projected(S,i+3+e,1<<e,1,f,saving)
        U0=projected(U,i+2,1,0,f,saving)
        u0=projected(u,i+1,0,1,f,saving)
        if U0[0]+u0[0] < s0[0]:
            s0=(U0[0]+u0[0],(U0[1],u0[1]))
        results.append(s0)
    total=sum(x[0] for x in results)
    assert n.bit_count()<=total
    def miss(cut):
        return (n-cut<1<<log2_floor(n) and
                cut.bit_count()>log2_floor(n)-log2_floor(cut))
    return (n,budget,total,results,all(miss(d) for d in (t*C,u*s,S*F)))


FIRST=[(0,0),(1,1),(2,0),(2,2),(4,3),(5,5),(6,6),(7,7),(8,8),(9,3)]
SECOND=[(0,0),(1,1),(2,2),(3,3),(4,0),(4,4),(6,6),(7,5),(8,8),(9,5),(10,9)]
THIRD=[(0,0),(1,1),(2,2),(3,0),(3,3),(5,5),(6,6),(7,7),(8,8),(9,4),
       (10,10),(11,11),(12,4),(13,12)]
FOURTH=FIRST[:7]+[(7,3),(8,5)]
LATE_HOLE=[(k,k) for k in range(6)] + [(6,0)] + [(k,k) for k in range(7,16)]
LATE_HOLE+=[(16,9),(17,17),(18,18),(19,9),(19,19),(21,20)]


def main():
    selected=[
        (FIRST,6,3,2,5,False,()),
        (SECOND,10,4,1,4,True,(0,1,3,3)),
        (THIRD,13,2,1,3,True,(1,1,0,3,3)),
        (FOURTH,8,2,1,4,False,()),
    ]
    for args in selected:print(certificate(*args),flush=True)
    assert certificate(*selected[2]) == (16925236,256,168,[(40,10),(64,5),(64,5)],True)
    expanded = (LATE_HOLE,20,5,1,1,True,(1,0,2,4,4))
    late=certificate(*expanded)
    early=certificate(*expanded,include_earlier=True)
    assert late==(8608952040,256,320,[(64,None),(128,None),(128,None)],True)
    assert early==(8608952040,256,128,[(40,17),(44,0),(44,0)],True)
    print("Cut extension control:",late[:3],early[:3])
    assert uniform_binary_budget(2129,1069,14)==(40,64)
    counts=Counter()
    for (p,j,*_),e,h,m,(echo,tail) in product(
            selected,(1,2,4), (1,2,4), (2,3,5), ((False,()),(True,(0,)),(True,(1,1,0,3,3)))):
        n,budget,cost,results,old=certificate(p,j,e,h,m,echo,tail)
        counts['all']+=1
        counts['closed']+=cost<=budget
        w,t=label_prefix(p)[-1],label_prefix(p)[j]
        fixed,guarantee=uniform_binary_budget(w,t,len(p))
        U,u=2*w+t,w+t
        tail_pairs=[(1,0)]+([(1,1)] if echo else [])
        for v in tail:
            delta=tail_pairs[v]
            a,b=tail_pairs[-1]
            tail_pairs.append((a+delta[0],b+delta[1]))
        f,hh=tail_pairs[-1]
        q=f+hh
        unit=cap(q,len(tail_pairs)-1)
        assert n.bit_count()<=fixed*unit and guarantee*unit<=budget
        if old:
            counts['three deletion failures']+=1
            counts['three deletion failures now closed']+=cost<=budget
    print(dict(counts))


if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    main()
