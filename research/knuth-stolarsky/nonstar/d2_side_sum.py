"""Exact finite controls for the d=2 side-sum split. Python 3.10+."""
from collections import Counter
from itertools import combinations


def visit(prefix, j, h, e, r, s, tail_length, counts, examples):
    i = len(prefix) - 1
    a, b, w = prefix[j], prefix[h], prefix[-1]
    delta = i-j
    z = a+b
    u = w+z
    P=(u+w)<<e
    if not (u<2*w and P>3*u):
        return
    B=(2*r+s)<<e
    C=B+s
    core_length=e+2+tail_length
    L=i+3+core_length
    n=2*P*r+(P+u)*s
    k=n.bit_length()-1
    scale=1<<k
    assert n==w*(C+B)+z*C
    budget=1<<(L-k)
    def cap(length,x):
        assert x.bit_count()<=1<<(length-x.bit_length()+1)
        return 1<<(length-x.bit_length()+1)
    head=cap(i+core_length+1,w*(C+B))
    cap_a=cap(j+core_length,a*C)
    cap_b=cap(h+core_length,b*C)
    cap_z=cap(j+1+core_length,z*C)
    assert 2*head<=budget and 2*max(cap_a,cap_b)<=budget
    assert (cap_z*2<=budget)==(z*C<<(delta+1)>=scale)
    assert n.bit_count()<=budget
    old=head+cap_a+cap_b<=budget
    small=u*s
    edge=(n-small>=scale or small.bit_count()<=k-small.bit_length()+1)
    if not old and not edge:
        counts["older three terms and edge miss"]+=1
    counts["all"]+=1
    grouped=head+cap_z<=budget
    counts["side-sum closes"]+=grouped
    counts["new after both"]+=grouped and not old and not edge
    key=(tuple(prefix),a,b,e,r,s,n)
    if grouped and not old and not edge:
        examples.setdefault("new",key)
    if not grouped:
        assert z*C<<(delta+1)<scale
        assert ((2<<(delta))-1)*z<2*w
        loss=(a<<delta)-w
        assert 0<=2*loss<a-((2<<delta)-1)*b
        assert all(prefix[t]==2*prefix[t-1] for t in range(j+2,i+1))
        if prefix[j+1]!=2*a:
            y=prefix[j+1]-a
            assert (a-y)<<delta<a-((2<<delta)-1)*b
        if not (edge or old):
            counts["all three methods miss"]+=1
            examples.setdefault("miss",key)


def suffixes(maximum):
    def rec(path,left,uses):
        if uses==2:
            yield (*path[-1],len(path)-1)
        if not left:
            return
        r,s=path[-1]
        if uses<2:
            yield from rec(path+[(r,s+1)],left-1,uses+1)
        for r0,s0 in path:
            yield from rec(path+[(r+r0,s+s0)],left-1,uses)
    yield from rec([(1,0)],maximum,0)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    R=list(suffixes(7))
    counts=Counter()
    examples={}
    for prefix in ([1,2,3,4,5,8,13,26,52,104], [1,2,4,5,8,16,21,42,47,89,178],
                   [1,2,4,5,8,16,21,42,47,94,188], [1,2,4,5,8,16,21,42,47,52,99,198]):
        for h,j in combinations(range(len(prefix)-1),2):
            for e in (1,2,3,4):
                for r,s,length in R:
                    visit(prefix,j,h,e,r,s,length,counts,examples)
    print(counts)
    print(examples)
    prefix=(1,2,3,4,5,8,13,26,52,104)
    named=Counter()
    visit(prefix,6,4,3,128,33,9,named,{})
    assert named["all"]==named["new after both"]==1
    values=[1]
    parents=[(0,0),(0,1),(0,2),(0,3),(3,3),(4,5),(6,6),(7,7),(8,8),
             (9,4),(10,6),(11,9),(12,12),(13,13),(14,14),(15,11),(15,15),
             (17,17),(18,18),(19,16),(20,20),(21,21),(22,22),(23,23),(24,24),(25,16)]
    for p,q in parents:
        values.append(values[p]+values[q])
        assert values[-1]>values[-2]
    assert values[-1]==526538
    holes=[i for i,pair in enumerate(parents,1) if i-1 not in pair]
    assert holes==[5,17]
    assert all(sum(p<h for pair in parents[h-1:] for p in pair)==4 for h in holes)
    assert not any(p<holes[0] for pair in parents[holes[1]-1:] for p in pair)
    assert not any(all(p>=cut for pair in parents[cut:] for p in pair)
                   for cut in range(holes[0],holes[1]))
    print("526538 parent and cap control passed")
