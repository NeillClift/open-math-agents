"""Replay two labelled, one-side-operand controls using Python 3.10 or later.

The optional --last-site switch replays the companion physical last-site checker.
"""
from itertools import product
from functools import lru_cache
import sys


def log2_floor(value):
    return value.bit_length() - 1


def population_cap(value, length):
    return 1 << (length - log2_floor(value))


def append_gate(values, parents, a, b):
    assert a < len(values) and b < len(values)
    value = values[a] + values[b]
    assert value > values[-1]
    parents.append((a, b))
    values.append(value)
    return len(values) - 1


def realizes_star_pair(small, large, depth):
    """Exhaust every increasing star chain of at most depth ending at large."""
    def search(seq, left, seen):
        top = seq[-1]
        if top == large:
            return seen
        if left == 0 or top << left < large or (top > small and not seen):
            return False
        for addend in reversed(seq):
            target = top + addend
            if target <= large and search(seq + [target], left-1, seen or target == small):
                return True
        return False
    return search([1], depth, small == 1)


def minimum_shift_cost(target_w, target_t, atoms):
    """Find the least cap for a positive shifted sum in the two formal operands.

    An atom used twice at a bit can instead be used once a bit higher.
    Enumerate all subsets at the low bit, retaining exactly the two required
    parities, then divide the still-required coefficients by two.
    """
    subsets = [(0, 0, 0)]
    for w,t,cost in atoms:
        subsets += [(a+w,b+t,c+cost) for a,b,c in subsets]
    @lru_cache(maxsize=None)
    def visit(a,b):
        if a == b == 0:
            return 0
        return min(cost+visit((a-w)//2,(b-t)//2) for w,t,cost in subsets
                   if w<=a and t<=b and (a-w)%2 == 0 and (b-t)%2 == 0)
    return visit(target_w,target_t)


def build(initial_gates, j, e, h, m, echo, tail, replay=False):
    values, parents = [1], [()]
    def gate(a,b):
        return append_gate(values, parents, a, b)
    def plus(j):
        return gate(len(values)-1, j)
    def double():
        return plus(len(values)-1)
    for a,b in initial_gates:
        gate(a,b)
    i = len(values)-1
    t,w = values[j],values[i]
    ancestors = {i}
    for k in reversed(range(1,i+1)):
        if k in ancestors:
            ancestors.update(parents[k])
    assert j in ancestors
    u = plus(j)
    U = plus(i)
    for _ in range(e):
        p = double()
    save = plus(u)
    gate(p,p)
    for _ in range(h):
        double()
    plus(save)
    for _ in range(m):
        x = double()
    v = plus(save)
    coordinates = [(1,0)]
    if echo:
        plus(x)
        coordinates.append((1,1))
    for ix in tail:
        plus(v+ix)
        f,hc = coordinates[-1]
        a,b = coordinates[ix]
        coordinates.append((f+a,hc+b))
    f,hc = coordinates[-1]
    q = f+hc
    g = len(coordinates)-1
    r,s = q << (h+m),(q << m)+f
    B,C = (2*r+s)<<e, ((2*r+s)<<e)+s
    n = values[-1]
    length = len(values)-1
    assert n == w*(B+C) + t*C
    assert n == (values[U]*q << (e+h+m+1))+(values[save]*q << m)+values[save]*f
    assert length == i+e+h+m+g+6
    assert q <= 2*f <= 2*q
    def costs(z, saving):
        def cap(idx):
            return population_cap(values[idx]*z, idx+g-saving)
        side = cap(i)+cap(j)
        uc, Uc = min(cap(u),side), min(cap(U),side)
        Sc = min(cap(save),Uc+uc)
        for v0,v1 in ((values[u],uc),(values[U],Uc),(values[save],Sc)):
            assert (v0*z).bit_count() <= v1
        return Uc, Sc
    Uq,Sq = costs(q,0)
    Uf,Sf = costs(f,int(echo))
    costs = Uq,Sq,Sf
    budget = population_cap(n,length)
    assert n.bit_count() <= sum(costs)
    misses = []
    for cut in (values[u]*s, t*C):
        misses.append(n-cut < (1<<log2_floor(n)) and cut.bit_count()>log2_floor(n)-log2_floor(cut))
    cut = values[save]*f
    sf_misses = (n-cut < 1<<log2_floor(n) and
                 cut.bit_count()>log2_floor(n)-log2_floor(cut))
    def coalesce(q_count,f_count,factor,saving):
        sw,st = (2<<e)+1,(1<<e)+1
        atoms = [(x,y,population_cap((w*x+t*y)*factor,idx+g-saving)) for x,y,idx in
                 ((1,0,i),(0,1,j),(1,1,u),(2,1,U),(sw,st,save))]
        a = (2<<(e+h+m+1))*q_count + sw*((q_count<<m)+f_count)
        b = (1<<(e+h+m+1))*q_count + st*((q_count<<m)+f_count)
        assert n >= (a*w+b*t)*factor
        return minimum_shift_cost(a,b,atoms)
    if f==q:
        coalesced = coalesce(1,1,q,0)
    else:
        coalesced = coalesce(1,0,q,0)+coalesce(0,1,f,int(echo))
    assert n.bit_count() <= coalesced <= sum(costs)
    holes = [k for k in range(1,len(values)) if k-1 not in parents[k]]
    assert len(holes)==2
    if replay:
        from mass_last_site_check import inspect
        from bridge_exchange import aligned, rewrite
        assert inspect(parents)[:3] == (4,False,"residual separate")
        assert not aligned(values,parents,*holes) and not rewrite(values,parents,holes[0])
        assert all(sum(z<k for edge in parents[k:] for z in edge)==4 for k in holes)
        assert all(values[k]-values[k-1] not in values[:k] for k in holes)
    return n,budget,costs,misses,(q,f),sf_misses,coalesced


def main():
    first = [(0,0),(1,1),(2,0),(2,2),(4,3),(5,5),(6,6),(7,7),(8,8),(9,3)]
    second = [(0,0),(1,1),(2,2),(3,3),(4,0),(4,4),(6,6),(7,5),(8,8),(9,5),(10,9)]
    replay = "--last-site" in sys.argv
    hit = build(first,6,3,2,5,False,(),replay)
    assert hit == (1052911,64,(12,24,24),[True,True],(1,1),False,60)
    miss = build(second,10,4,1,4,True,(0,1,3,3),replay)
    assert miss == (16784664,128,(32,64,48),[True,True],(15,9),True,144)
    third = [(0,0),(1,1),(2,0),(2,2),(4,3),(5,5),(6,6),(7,3),(8,5)]
    carry_hit = build(third,8,2,1,4,False,(),replay)
    assert carry_hit == (65987,64,(16,32,32),[True,True],(1,1),False,80)
    fourth = [(0,0),(1,1),(2,2),(3,0),(3,3),(5,5),(6,6),(7,7),(8,8),(9,4),
              (10,10),(11,11),(12,4),(13,12)]
    stubborn = build(fourth,13,2,1,3,True,(1,1,0,3,3),replay)
    assert stubborn == (16925236,256,(64,128,128),[True,True],(19,10),True,320)
    assert not realizes_star_pair(179,341,11)
    assert realizes_star_pair(520,861,13)
    # These larger exhaustive depth-first searches are optional.
    if "--large-star-pairs" in sys.argv:
        assert not realizes_star_pair(1069,2129,14)
        assert not realizes_star_pair(3198,5327,16)
    cases = sum(1 for _ in (
        build(prefix,j,e,h,m,echo,tail)
        for prefix,j in ((first,6),(second,10))
        for e,h,m in product(range(1,6),range(1,6),range(1,7))
        for echo,tail in ((False,()),(True,()),(True,(0,)),(True,(0,1,3,3)))
    ))
    print("Validated physical suffixes:", cases)
    print("Previous carry tests miss, three-term bound succeeds:", hit)
    print("Both tests miss, original prefix has no same-length star pair:", miss)
    print("Both tests miss for the double pair obstruction:", stubborn)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
