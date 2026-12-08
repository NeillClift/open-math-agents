from functools import cache
from math import prod
from collections import Counter
from check_nonstar_two_zeros import order_match, path_masks, population_cap, endpoint_pairs
from mixed_coarse import run

@cache
def worst_num(segment):
    best=0
    for u in path_masks(len(segment)):
        a=b=1
        for i,w in enumerate(segment):
            # sum over T of 2 to the total mismatch on U xor T.
            if u>>i&1: a,b=(a<<w)+b,a<<w
            else: a,b=a+(b<<w),a
        best=max(best,a)
    return best

def signed_groups(word,t,cap):
    heavy=sum(1<<i for i,w in enumerate(word) if w>t)
    mask=heavy; total=0
    while True:
        if not(mask&(mask<<1)):
            blocked=heavy|(mask<<1)|(mask>>1)
            n=1;start=0
            for i in range(len(word)+1):
                if i==len(word) or blocked>>i&1:
                    if start<i:n*=worst_num(word[start:i])
                    start=i+1
            total+=population_cap(n)
            if total>cap:return False
        if not mask:return True
        mask=(mask-1)&heavy

def verify(z):
    opens=run(z); counts=Counter(); survivors={}
    for h,rows in opens:
        f=sum(h);den=sum(w*n for w,n in enumerate(h))
        I=endpoint_pairs((f,))[0][0]
        def raw(c):return all(I<= (1<<(f-b))+max(1<<b,(2<<b)-(1<<z))-1 for b in range(c+1))
        for pairs,cm in rows:
            for word in order_match(pairs):
                counts[f,'orders']+=1
                a=b=1
                for w in word:a,b=(a<<w)+b,a<<w
                c=a.bit_length()-1-den
                if raw(c):continue
                counts[f,'test']+=1
                if any(signed_groups(word,t,1<<(f-c)) for t in (4,1,2,3,0)):continue
                counts[f,'open']+=1
                survivors.setdefault(f,[]).append(word)
    print(z,'orders, group checks, unresolved', [(f,counts[f,'orders'],counts[f,'test'],counts[f,'open']) for f in sorted({f for f,k in counts})],flush=True)
    return survivors

if __name__=='__main__':
    for z in (1,2):verify(z)
