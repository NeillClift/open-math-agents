from check_nonstar_two_zeros import endpoint_pairs,path_masks,feasible_cap
from mixed_orders import verify
from collections import Counter,defaultdict
from functools import cache

@cache
def groups(word,high,signs):
    values=defaultdict(list)
    for s in path_masks(len(word)):
        m=s^signs
        key=m&high
        values[key].append(sum(w for j,w in enumerate(word) if (m^key)>>j&1))
    answer=[]
    for h,vals in values.items():
        e=max(vals); cs=Counter(e-x for x in vals)
        coins=tuple(cs[k] for k in range(max(cs)+1))
        value=sum(a<<k for k,a in enumerate(coins))
        answer.append((h.bit_count(),e,value,coins))
    return answer

def residual(w,h,s,L,binades,k):
    k['nodes']+=1
    dat=groups(w,h,s)
    d=max(e+n*L for n,e,v,coin in dat)
    Q=sum(v<<(d-e-n*L) for n,e,v,coin in dat)
    left=[]; f=len(w)
    for c in binades:
        loss=Q-(1<<(d+c))
        if loss<0:continue
        cap=0
        for n,e,v,coin in dat:
            lo=max(0,v-(loss>>(d-e-n*L)));hi=v if h else min(v,(1<<(e+c+1))-1)
            b=feasible_cap(coin,lo,hi)
            if b<0:break
            cap+=b
        else:
            if cap>1<<(f-c):left.append(c)
    if not left:return True
    if not h:
        print('WITNESS',w,s,left,flush=True)
        return False
    # Partition, failing at any unverified tail. A group with no remaining H
    # sites chosen may be absent in a signed family, so allow default e0=0.
    T=max((e for n,e,v,coin in dat if n==0),default=0)+f+2
    if L>=T:
        print('UNRESOLVED TAIL',w,h,s,L,left,flush=True)
        return False
    for v in range(L,T):
        for i in range(f):
            if h>>i&1:
                word=w[:i]+(v,)+w[i+1:]
                if not residual(word,h^(1<<i),s,v,left,k):return False
    return residual(w,h,s,T,left,k)

def finish(z,controls):
    k=Counter();open_cases=[]
    for f,words in controls.items():
        I=endpoint_pairs((f,))[0][0]
        def raw(c):return all(I<=(1<<(f-b))+max(1<<b,(2<<b)-(1<<z))-1 for b in range(c+1))
        for word in words:
            den=sum(word)
            h=sum(1<<i for i,w in enumerate(word) if w==5)
            eligible=sum(1<<i for i,w in enumerate(word) if w)
            s=eligible
            while True:
                a=b=1
                for i,w in enumerate(word):
                    if s>>i&1:a,b=a+(b<<w),a
                    else:a,b=(a<<w)+b,a<<w
                c=a.bit_length()-1-den
                k['signed words']+=1
                if not raw(c):
                    k['residual roots']+=1
                    if not residual(word,h,s,5,range(c+1),k):open_cases.append((word,s))
                if not s:break
                s=(s-1)&eligible
            groups.cache_clear()
    print(z,'signed results',k,'open cases',len(open_cases),flush=True)
    return open_cases

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for z in (0,1,2):
        controls=verify(z)
        assert not finish(z,controls)
