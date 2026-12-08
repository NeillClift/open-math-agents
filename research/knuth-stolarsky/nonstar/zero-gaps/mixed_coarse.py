from itertools import product
from collections import Counter
import json
from functools import cache
from check_nonstar_two_zeros import population_cap,matchings,matching_mass,endpoint_pairs

def open_histograms(z):
    for f in range(z,96):
        path_count=endpoint_pairs((f,))[0][0]
        max_c=endpoint_pairs((z,f-z))[0][0].bit_length()-1-(f-z)
        def raw(c):
            return all(path_count<=(1<<(f-b))+max(1<<b,(2<<b)-(1<<z))-1 for b in range(c+1))
        for r in range(f-z+1):
            k=f-z-r
            c=min(max_c,((1<<z)*3**k*33**r).bit_length()-1-k-5*r)
            if raw(c) or (1<<r)*population_cap((1<<z)*17**k)<=1<<(f-c): continue
            for n1 in range(k+1):
                for n2 in range(k-n1+1):
                    for n3 in range(k-n1-n2+1):
                        hist=(z,n1,n2,n3,k-n1-n2-n3,r)
                        den=sum(w*n for w,n in enumerate(hist))
                        n=1; left=f; cap=1<<f
                        for w,count in enumerate(hist[:5]):
                            n*=((1<<w)+1)**count; left-=count
                            cap=min(cap,(1<<left)*population_cap(n))
                        c=min(max_c,(n*33**r).bit_length()-1-den)
                        if raw(c) or cap<=1<<(f-c):continue
                        c=endpoint_pairs(hist)[0][0].bit_length()-1-den
                        if raw(c) or cap<=1<<(f-c):continue
                        yield hist

@cache
def mixed_pair(pair,t):
    light=[x for x in pair if 0<=x<=t]
    h=sum(x>t for x in pair)
    n=1
    for signs in product([-1,1],repeat=len(light)):
        exps=[0]+[w*s for w,s in zip(light,signs)]
        top=max(exps)
        n=max(n,sum(1<<(top-x) for x in exps))
    return n,h

@cache
def bound(matching,threshold):
    products={1:1}
    for p in matching:
        value,h=mixed_pair(p,threshold)
        nxt=Counter()
        for n,k in products.items():
            nxt[n*value]+=k
            if h:nxt[n]+=k*h
        products=nxt
    return sum(population_cap(n)*k for n,k in products.items())

def run(z):
    results=Counter();opens=[];sizes=Counter()
    for hist in open_histograms(z):
        h=tuple(hist);f=sum(h);den=sum(w*n for w,n in enumerate(h))
        C=endpoint_pairs(h)[0][0].bit_length()-1-den
        ip=endpoint_pairs((f,))[0][0]
        raw=lambda c: all(ip<= (1<<(f-b))+max(1<<b,(2<<b)-(1<<z))-1 for b in range(c+1))
        off=f%2;rows=[]
        for m in matchings((1,)+h if off else h):
            pairs=tuple((a-off,b-off) for a,b in m)
            c=min(C,matching_mass(pairs))
            if raw(c) or any(bound(pairs,t)<=1<<(f-c) for t in (4,1,2,3,0)):continue
            rows.append((pairs,c))
        if rows:
            results[f]+=1;sizes[f]+=len(rows);opens.append((h,rows))
    print(z,'gaps open histograms',sorted(results.items()),'pairings',sum(sizes.values()),'by f',sorted(sizes.items()),flush=True)
    return opens

if __name__=='__main__':
    for zeros in (1,2): run(zeros)
