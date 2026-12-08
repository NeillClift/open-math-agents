"""Exact-rational oracle for the mandatory-site interval bound, Python 3.10+."""
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import Counter

def build(x):
    pairs=[]
    for i,n in enumerate(x[1:],1):
        if n-x[i-1] in x[:i]:
            pairs.append((i-1,x.index(n-x[i-1])))
        else:
            pairs.append(next((j,k) for j in range(i-1,-1,-1) for k in range(j,-1,-1) if x[j]+x[k]==n))
    return pairs

def raw_path_count(pairs):
    vals=[1]
    for i,(j,k) in enumerate(pairs,1):
        vals.append(vals[j] if j==k==i-1 else vals[j]+vals[k])
    return vals[-1]

def independent_path_rows(x,pairs):
    """Enumerate actual backwards decision paths, group by selected crossing arc occurrence."""
    d=0; graph={}; holes=[]
    for i,(j,k) in enumerate(pairs,1):
        if j<i-1: holes.append(i)
        if j==k==i-1: d+=1
        graph[i]=(j,k)
    by={}
    def rec(i,numerator,trace):
        if i==0:
            by[trace]=by.get(trace,0)+numerator
            return
        a,b=graph[i]
        if a==b==i-1:
            rec(i-1,numerator*2,trace)
        else:
            for bit,j in enumerate((a,b)):
                crossed=j<i-1 and any(j<z<=i for z in holes)
                rec(j,numerator,((i,bit),)+trace if crossed else trace)
    rec(len(x)-1,1,())
    return sorted(Fraction(num,1<<d) for num in by.values())

def floor_log(x):
    return x.numerator.bit_length()-1-(x.denominator.bit_length()-1)

def analyze(x, pairs=None, check=True, grouped=False):
    if pairs is None:pairs=build(x)
    D=[0]; intervals=[]; points=[]
    for i,(j,k) in enumerate(pairs,1):
        assert k<=j<i and x[i]==x[j]+x[k]
        D.append(D[-1]+(j==k==i-1))
        if j<i-1: points.append(i)
        for a in (j,k):
            if a<i-1:
                intervals.append((a,i,D[-1]-D[a]))
    X=[]; H=[]
    for I in intervals:
        (X if any(I[0]<h<=I[1] for h in points) else H).append(I)
    def P(items):
        e=[Fraction(1)]
        for i in range(1,len(x)):
            e.append(e[-1]+sum((e[a]/(1<<w) for a,b,w in items if b==i),Fraction(0)))
        return e[-1]
    def disjoint(a,b):return a[1]<=b[0] or b[1]<=a[0]
    def rec(h,chosen):
        if h==len(points):
            yield tuple(chosen);return
        for I in X:
            if I[0]<points[h]<=I[1] and (not chosen or chosen[-1][1]<=I[0]):
                after=h+1
                while after<len(points) and points[after]<=I[1]:after+=1
                yield from rec(after,chosen+[I])
    b=0;W=Fraction(0);B=Fraction(0);cap=Fraction(0);parts=[]
    groups={}
    for J in rec(0,[]):
        b+=1
        weight=Fraction(1,1<<sum(I[2] for I in J));W+=weight
        eligible=[I for I in H if all(disjoint(I,j) for j in J)]
        link=P(eligible)
        if check:
            B+=weight*link
            parts.append(weight*link)
        term_cap=Fraction(2)**(len(eligible)-floor_log(link))
        cap+=term_cap
        if grouped:
            key=link if grouped=="equal-mass" else tuple(eligible)
            z,minimum=groups.get(key,(Fraction(0),term_cap))
            groups[key]=z+weight,min(minimum,term_cap)
    if grouped:
        cap=sum(z.numerator.bit_count()*minimum for z,minimum in groups.values())
    actual=Fraction(x[-1],1<<D[-1])
    if check:
        assert B==actual
        assert sorted(parts)==independent_path_rows(x,pairs)
    A=P(H);h=len(points);k=len(X);delta=floor_log(actual)-floor_log(A)
    end=b*Fraction(2)**(h+delta)<=2**k
    assert not end or x[-1].bit_count()<=2**(len(x)-x[-1].bit_length())
    exact=cap<=2**(len(x)-x[-1].bit_length())
    assert not end or exact
    return h,k,b,W,A,actual,delta,end,exact,cap

def small(limit):
    lengths={1:0};chains=[(1,)];counts=Counter(); sample={}
    for depth in range(1,limit+1):
        nexts=[]
        for c in chains:
            for y in sorted({a+b for a,b in combinations_with_replacement(c,2) if a+b>c[-1]}):
                new=c+(y,)
                if depth<limit:nexts.append(new)
                if lengths.setdefault(y,depth)<depth or all(new[i]-new[i-1] in new[:i] for i in range(1,len(new))):continue
                h,k,b,W,A,B,delta,end,exact,cap=analyze(new)
                counts[depth,end]+=1;sample.setdefault((h,end),new);counts[depth, 'exact']+=exact
                budget=2**(depth-y.bit_length()+1)
                raw=raw_path_count(build(new))
                if exact and raw>budget:
                    sample.setdefault('raw_exceeded',(new,raw,cap,budget))
                    counts[depth,'overraw']+=1
                if not exact:
                    sample.setdefault('first-failing',(new,raw,cap,budget))
        chains=nexts
        print(depth,counts[depth,True],counts[depth,False],counts[depth,'exact'],counts[depth,'overraw'])
    print('samples',sample)

if __name__=='__main__':
    for x in ((1,2,4,8,9,12,21),(1,2,4,8,9,12,21,23),(1,2,4,8,9,12,21,30,39,48,57)):
        print(x,analyze(x))
    small(9)
