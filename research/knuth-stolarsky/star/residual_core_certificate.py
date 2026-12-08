"""Verify the finite part of the star-chain residual-core argument.

Run with Python 3.10+ and no arguments, without -O. All numerical proof
decisions use integers or fractions. See residual-core-proof.txt for the
infinite-rank, essentiality, absorption and propagation assumptions.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
from collections import Counter,defaultdict
import sys

def power(e):
    return (1<<e) if e>=0 else F(1,1<<-e)

def independent_counts(r, edges):
    masks=range(1<<r)
    independent=[s for s in masks if not any(s&e==e for e in edges)]
    return tuple(sum(not s&blocked for s in independent) for blocked in masks)

def graphs(r):
    vertices=list(range(r))
    required={0:[],2:[3],3:[3,6],4:[3,12],5:[3,12,24],6:[3,12,48]}[r]
    pairs=[(1<<i)|(1<<j) for i in vertices for j in vertices[i+1:]]
    more=[e for e in pairs if e not in required]
    for g in range(1<<len(more)):
        yield required+[e for i,e in enumerate(more) if g>>i&1]

@lru_cache(None)
def explore(C,r,H,limit=7):
    K=1<<C
    h=(H-1).bit_length()
    def rank(t):
        B=1<<max(0,t+r-C)
        return max(1, (B-h)//t-2)
    high=next(t for t in range(2,20) if rank(t)>limit)
    assert high<=18 and power(18+r-C)*17>=18*19 and rank(18)>1
    @lru_cache(None)
    def tail(q):
        stop=18
        return prod(1+F(1,1<<max(limit+1,rank(t))) for t in range(q+1,stop)) / (1-F(1,1<<(rank(stop)-1)))
    counts=Counter(); live=[]
    for q in range(high):
        for W in combinations_with_replacement(range(1,limit+1),q):
            if any(w<rank(t) or (sum(W[:t])+3*t+h)<=power(t+r-C) for t,w in enumerate(W,1)):
                continue
            def rec(beta,U,E):
                t=len(beta)
                B=power(t+r-C)
                seed=6<=E and E<=2*B
                if t<q and seed:return
                if U*tail(q)*prod(1+F(1,1<<w) for w in W[t:])<K:return
                if t==q:
                    if seed:
                        if U<K:return
                        # For q=p, bound the scaled integer excess over K.
                        excess=(U-K)*(1<<(E-C))
                        if (int(excess)+1).bit_length()<=B:return
                        if E-W[-1]-beta[-1]<=B:return
                    counts['leaves']+=1
                    live.append((W,beta))
                    return
                for b in range(3):
                    rec(beta+(b,),U*(1+F(1,1<<(W[t]+b))),E+W[t]+b)
            rec((),F(H),C)
    return counts,live

def layouts(C,r,core,leaves,limit=7):
    K=1<<C; openrows=[]; counts=Counter()
    h=(core[0]-1).bit_length()
    def rank(t):
        return max(1, ((1<<max(0,t+r-C))-h)//t-2)
    @lru_cache(None)
    def tail(q):
        return prod(1+F(1,1<<max(limit+1,rank(t))) for t in range(q+1,18))/(1-F(1,1<<(rank(18)-1)))
    for W,beta in leaves:
        q=len(W)
        bounds=[prod(1+F(1,1<<(w+b)) for w,b in zip(W[t:],beta[t:]))*tail(q) for t in range(q+1)]
        def rec(t,patterns,actual,nzero,wt):
            # pattern = chosen positive mask, anchor mask, residual-edge neighbors, raw sum
            if actual>=K:
                if t==q:
                    assert actual.numerator.bit_count()<=power(t+r-C),(W,beta,actual)
                    counts['endpoint']+=1
                return
            if 6<=C+wt+nzero<=power(t+r+1-C) or actual*bounds[t]<K:
                return
            if t==q:
                counts['open']+=1
                if len(openrows)<20:openrows.append((W,beta,actual,patterns))
                return
            w=W[t];births=beta[t]
            born=((1<<births)-1)<<nzero
            for old in range(1<<nzero):
                if old.bit_count()+births>2:continue
                hit=born|old
                for edges in range(1<<t):
                    for residual in range(1<<r):
                        add=[(s|1<<t,aa|hit,rr|residual,c+w) for s,aa,rr,c in patterns if not edges&s]
                        val=actual+sum(F(core[res],1<<(c+a.bit_count())) for _,a,res,c in add)
                        rec(t+1,patterns+add,val,nzero+births,wt+w)
        rec(0,[(0,0,0,0)],F(core[0]),0,0)
    return counts,openrows


def first_stage():
    """Recompute size/grade packing filter, including C=0, in the proved box."""
    rows=defaultdict(list)
    for r in (0,*range(2,32)):
        H=3**(r//2) if r%2==0 else 5*3**((r-3)//2)
        for C in range(27):
            if (H+1).bit_length()-1 <= power(r-C):
                continue
            mass=F(H); previous=0
            for g in range(1,49):
                maxrow=6 if g==1 else 1<<(g+2)
                n=0
                while (H*maxrow**n+1).bit_length()-1 > power(r+n-C):
                    n+=1
                rank_cap=n-1
                assert rank_cap>=previous
                mass*=(1+F(1,1<<g))**(rank_cap-previous)
                previous=rank_cap
            if mass >= (1<<C)*(1-F(64,1<<48)):
                rows[r].append(C)
    assert sum(map(len,rows.values()))==64
    return rows


def full():
    if not __debug__:
        raise RuntimeError('Run this certificate with assertions enabled (omit -O).')
    for r,Cs in first_stage().items():
        H=3**(r//2) if r%2==0 else 5*3**((r-3)//2)
        for C in Cs:
            K=1<<C
            # No vertices outside the fixed core and independent untouched anchors.
            for n in range(K,min(2*K,H+1)):
                if n.bit_count()>power(r-C):
                    assert (r,C,n)==(8,6,79)
                    # Without a perfect matching the spanning packing has
                    # two P3 and one K2, yielding <=75. With a perfect
                    # matching there are 81 choices; one further edge
                    # forbids the choice of its ends, costing >=9 choices.
                    assert 5*5*3 < n < 3**4 and 3**4-3**2<n
            counts,boxlist=explore(C,r,min(H,K-1))
            if not boxlist:
                continue
            assert r in (0,2,3,4,5,6)
            if r==6:
                assert C==5
                assert all(not explore(C,r,h1)[1] for h1 in range(1,27))
                # The only admissible 6-vertex core with 27 sets is three edges.
                # Two P3 components yield only 25; extra edges strictly reduce I.
                tested=[[3,12,48]]
            else:
                tested=graphs(r)
            bounded=Counter()
            totals=Counter()
            for e in tested:
                core=independent_counts(r,e)
                if core[0]>=K:
                    continue  # For p>0, the empty charged prefix must be proper.
                _,boxes=explore(C,r,core[0])
                nums,opened=layouts(C,r,core,boxes)
                assert not opened,(r,C,e,opened[0])
                bounded[len(boxes)]+=1
                totals.update(nums)
            print(r,C,'upper boxes',len(boxlist),'endpoints',totals['endpoint'],flush=True)
    print('All residual-core cases passed.')

if __name__=='__main__':
    if len(sys.argv)==1:
        full()
        raise SystemExit(0)
    r=int(sys.argv[1])
    Cs=list(map(int,sys.argv[2:]))
    for edge in graphs(r):
        core=independent_counts(r,edge)
        for C in Cs:
            n,a=explore(C,r,core[0])
            z,b=layouts(C,r,core,a)
            print(r,edge,C,n,z,b[:1],flush=True)
