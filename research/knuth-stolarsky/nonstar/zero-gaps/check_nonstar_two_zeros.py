"""Exact certificate for up to two zero gaps in nonconsecutive minor-choice sets.
Run Python 3.10 or later with no -O. For the proof see two-zero-proof.txt.
"""
from collections import Counter, defaultdict
from functools import cache
from math import prod


def population_cap(n):
    return (n + 1).bit_length() - 1


@cache
def endpoint_pairs(counts):
    """Maximal (mass of word, mass without last) at common scale 2^sum(weights)."""
    if not any(counts):
        return ((1, 1),)
    pairs = set()
    for w, n in enumerate(counts):
        if not n:
            continue
        other = counts[:w] + (n - 1,) + counts[w+1:]
        for a, b in endpoint_pairs(other):
            pairs.add(((a << w) + b, a << w))
    maximal = []
    for a, b in sorted(pairs, reverse=True):
        if not maximal or b > maximal[-1][1]:
            maximal.append((a, b))
    return tuple(maximal)


def group_cap(word, cutoff):
    heavy = sum(1 << i for i,w in enumerate(word) if w > cutoff)
    total = 0
    choose = heavy
    while True:
        if not (choose & (choose << 1)):
            blocked = heavy | (choose << 1) | (choose >> 1)
            a = prior = 1
            maximum = old_maximum = denominator = 0
            for i, w in enumerate(word):
                if (blocked >> i) & 1:
                    prior, old_maximum = a, maximum
                else:
                    a, prior = (a << w) + prior, a << w
                    maximum, old_maximum = max(maximum, old_maximum+w), maximum
                    denominator += w
            # Every permitted light subset has exponent at most maximum.
            unit = 1 << (denominator-maximum)
            assert a % unit == 0
            total += population_cap(a // unit)
        if choose == 0:
            break
        choose = (choose-1) & heavy
    return total


@cache
def feasible_cap(coins,lo,hi):
    """Exact largest population in [lo,hi] attainable with the given coins."""
    nbit=hi.bit_length()
    table={ (0,0,0):0 }
    for j in range(max(nbit,len(coins))):
        count=coins[j] if j<len(coins) else 0
        low=(lo>>j)&1
        high=(hi>>j)&1
        step={}
        for (carry,sl,sh),score in table.items():
            for v in range(carry,carry+count+1):
                bit=v&1
                key=(v//2,sl if bit==low else bit-low,sh if bit==high else bit-high)
                step[key]=max(step.get(key,-1),score+bit)
        table=step
    return max((v for (carry,sl,sh),v in table.items() if not carry and sl>=0 and sh<=0),default=-100000)


@cache
def matchings(hist):
    """Pair every letter; the caller adds a dummy letter for odd lengths."""
    if not any(hist): return {()}
    counts=list(hist)
    i=next(j for j,n in enumerate(counts) if n)
    counts[i]-=1
    found=set()
    for j in range(i,len(counts)):
        if counts[j]:
            counts[j]-=1
            found.update(tuple(sorted(((i,j),)+p)) for p in matchings(tuple(counts)))
            counts[j]+=1
    return found


def matching_group_bound(matching, threshold):
    """Group by the high subset, preserving one exclusion within each pair."""
    products=Counter({1:1})
    for p in matching:
        small=[w for w in p if 0<=w<=threshold]
        choices=sum(w>threshold for w in p)
        top=max(small,default=0)
        value=(1<<top)+sum(1<<(top-w) for w in small)
        after=Counter()
        for n,mult in products.items():
            after[n*value]+=mult
            if choices: after[n]+=mult*choices
        products=after
    return sum(population_cap(n)*mult for n,mult in products.items())


def matching_mass(matching):
    numerator=1; denominator_exp=0
    for pair in matching:
        weights=[w for w in pair if w>=0]
        top=max(weights)
        numerator*=(1<<top)+sum(1<<(top-x) for x in weights)
        denominator_exp+=top
    return numerator.bit_length()-1-denominator_exp


@cache
def path_masks(f):
    return tuple(m for m in range(1<<f) if not (m & (m<<1)))


@cache
def coefficient_table(word,high):
    groups=defaultdict(list)
    for mask in path_masks(len(word)):
        heavy=mask&high
        small=mask^heavy
        groups[heavy].append(sum(w for i,w in enumerate(word) if small>>i&1))
    entries=[]
    for heavy,powers in groups.items():
        e=max(powers)
        coins=Counter(e-k for k in powers)
        integer=sum(1<<(e-k) for k in powers)
        entries.append((heavy.bit_count(),e,integer,tuple(coins[j] for j in range(max(coins)+1))))
    return entries


def residual(word,high,minimum,binades,totals):
    totals['residual_nodes']+=1
    data=coefficient_table(word,high)
    den=max(e+size*minimum for size,e,n,coins in data)
    mass=sum(n<<(den-e-size*minimum) for size,e,n,coins in data)
    survivors=[]
    for c in binades:
        loss=mass-(1<<(den+c))
        if loss<0: continue
        bound=0
        for size,e,n,coins in data:
            lo=max(0,n-(loss>>(den-e-size*minimum)))
            hi=n if high else min(n,(1<<(e+c+1))-1)
            cap=feasible_cap(coins,lo,hi)
            if cap<0:
                assert not high  # The fully fixed word has no feasible value.
                break
            bound+=cap
        else:
            if bound>1<<(len(word)-c):
                survivors.append(c)
    if not survivors:return
    assert high,('unclosed fully specified word',word,survivors)
    # Cover all refinements. In the last box every unknown is >=cut.
    # If this box cannot be closed we must report failure, never prune.
    e0=next(e for size,e,n,coins in data if size==0)
    cut=e0+len(word)+2
    assert minimum<cut, ('unclosed heavy tail',word,high,minimum,survivors)
    for value in range(minimum,cut):
        for i in range(len(word)):
            if high>>i&1:
                actual=word[:i]+(value,)+word[i+1:]
                residual(actual, high^(1<<i),value,survivors,totals)
    residual(word,high,cut,survivors,totals)


def order_match(matching):
    """The dummy's partner, if any, is the final singleton in the word."""
    pairs=Counter(pair for pair in matching if pair[0]>=0)
    last=tuple(b for a,b in matching if a<0)
    def visit(word,left):
        if not left:
            yield word+last
        else:
            for pair,n in pairs.items():
                if not n:continue
                pairs[pair]-=1
                yield from visit(word+pair,left-1)
                if pair[0]!=pair[1]:
                    yield from visit(word+pair[::-1],left-1)
                pairs[pair]+=1
    yield from visit((),sum(pairs.values()))


def run(zero):
    totals=Counter()
    for f in range(zero,96):
        path_count=endpoint_pairs((f,))[0][0]
        max_c=endpoint_pairs((zero,f-zero))[0][0].bit_length()-1-(f-zero)
        @cache
        def raw(c):
            return all(path_count<=(1<<(f-b))+max(1<<b,(2<<b)-(1<<zero))-1 for b in range(c+1))
        for r in range(f-zero+1):
            k=f-zero-r
            c=min(max_c,((1<<zero)*3**k*33**r).bit_length()-1-k-5*r)
            if raw(c) or (1<<r)*population_cap((1<<zero)*17**k)<=1<<(f-c):continue
            for n1 in range(k+1):
                for n2 in range(k-n1+1):
                    for n3 in range(k-n1-n2+1):
                        hist=(zero,n1,n2,n3,k-n1-n2-n3,r)
                        den=sum(w*n for w,n in enumerate(hist))
                        n=1;left=f;u=1<<f
                        for w,count in enumerate(hist[:5]):
                            n*=((1<<w)+1)**count;left-=count
                            u=min(u,(1<<left)*population_cap(n))
                        c=min(max_c,(n*33**r).bit_length()-1-den)
                        if raw(c) or u<=1<<(f-c):continue
                        c=endpoint_pairs(hist)[0][0].bit_length()-1-den
                        if raw(c) or u<=1<<(f-c):continue
                        totals['profiles']+=1
                        offset=f%2
                        padded=(1,)+hist if offset else hist
                        for pp in sorted(matchings(padded)):
                            pairs=tuple((a-offset,b-offset) for a,b in pp)
                            cm=min(c,matching_mass(pairs))
                            totals['matchings']+=1
                            if any(matching_group_bound(pairs,t)<=1<<(f-cm) for t in (4,1,2,3,0)):
                                continue
                            totals['open_matchings']+=1
                            for word in order_match(pairs):
                                totals['orders']+=1
                                a=b=1
                                for w in word:a,b=(a<<w)+b,a<<w
                                cw=a.bit_length()-1-den
                                if raw(cw):continue
                                totals['group_orders']+=1
                                if any(group_cap(word,t)<=1<<(f-cw) for t in (4,3,2,1,0)):continue
                                totals['residual_orders']+=1
                                high=sum(1<<i for i,w in enumerate(word) if w==5)
                                residual(word,high,5,range(cw+1),totals)
    assert totals['profiles']=={1:72,2:416}[zero]
    print(zero,'zero gaps:',totals,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    run(1)
    run(2)
