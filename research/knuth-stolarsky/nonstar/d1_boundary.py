"""Check the single-use transfer at one- and two-addition prefix boundaries."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys


def prefixes(values, ops, holes, depth):
    if len(ops) == depth + 1:
        if holes == 1:
            yield values, ops
        return
    for a, b in combinations_with_replacement(range(len(ops)), 2):
        z = values[a]+values[b]
        new_holes = holes + (b != len(ops)-1)
        if z > values[-1] and new_holes <= 1:
            yield from prefixes(values+(z,), ops+((a,b),), new_holes, depth)


def ancestors(ops, roots):
    live = set(roots)
    for i in reversed(range(1, len(ops))):
        if i in live:
            live.update(ops[i])
    return live


def evaluate(ops):
    v=[1]
    for a,b in ops[1:]:
        v.append(v[a]+v[b])
        assert v[-1]>v[-2]
    return v


def finish(ops, sides):
    p=list(ops)
    w=len(p)-1
    for t in sides:
        p.append((t,len(p)-1))
    u=len(p)-1
    p.append((w,u))
    p.append((len(p)-1,len(p)-1))
    p.append((len(p)-1,len(p)-1))
    P=len(p)-1
    p.append((u,P))
    p.append((P,P))
    p.append((len(p)-1,len(p)-1))
    p.append((P+1,len(p)-1))
    p.append((len(p)-1,len(p)-1))
    p.append((P+1,len(p)-1))
    return p


def rewrite(ops,w,sides,j):
    old=finish(ops,sides)
    v=evaluate(old)
    q=[()]
    idx={0:0}
    expanded=[]
    use=w+1+sides.index(j)
    assert [i for i,pair in enumerate(old) if j in pair]==[use]
    for i in range(1,len(old)):
        if i==j:
            continue
        if i==use:
            a,b=ops[j]
            expanded.extend([idx[a],idx[b]])
            q.append((idx[i-1],idx[a]))
            q.append((len(q)-1,idx[b]))
        else:
            a,b=old[i]
            q.append((idx[a],idx[b]))
            if w<i<=w+len(sides):
                expanded.append(idx[a])
        idx[i]=len(q)-1
    vv=evaluate(q)
    new_w=idx[w]
    assert w-j>=1 and new_w==w-1
    assert all(v[i]==vv[ii] for i,ii in idx.items())
    assert len(q)==len(old) and len(expanded)==len(sides)+1
    assert q==finish(q[:new_w+1],expanded) or all(sorted(a)==sorted(b) for a,b in zip(q,finish(q[:new_w+1],expanded)))
    assert sum(i-1 not in pp for i,pp in enumerate(q[1:],1))<=2
    return v[-1], idx[w], expanded, q


def run(depth):
    counts=Counter()
    examples={}
    for values,ops in prefixes((1,), ((),), 0, depth):
        w=depth
        aw=ancestors(ops,[w])
        for d in (1,2):
            for sides in combinations(range(w),d):
                if sum(values[j] for j in sides)>=values[w]:
                    continue
                if len(ancestors(ops,[w,*sides]))<len(ops):
                    continue
                missing=set(sides)-aw
                counts[d,"live"]+=1
                if not missing:
                    continue
                n,ww,ex,q=rewrite(ops,w,sides,max(missing))
                counts[d,"move"]+=1
                if d==1 and len(set(ex))==1:
                    counts[d,"equal"]+=1
                elif d==1 and set(ex)-ancestors(q[:ww+1],[ww]):
                    # Two distinct sides, so the next transfer reaches d=3.
                    rewrite(q[:ww+1],ww,ex,max(set(ex)-ancestors(q[:ww+1],[ww])))
                    counts[d,"move again"]+=1
                holes=[i for i,pp in enumerate(ops[1:],1) if i-1 not in pp]
                first=holes[0]
                full=finish(ops,sides)
                width=sum(j<first for ii in range(first,len(full)) for j in full[ii])
                if width>=4 and (d,width) not in examples:
                    examples[d,width]=(values,sides,n,tuple(ops))
    print(depth,dict(sorted(counts.items())))
    for key in [(1,4),(2,4),(2,5)]:
        if key in examples:
            print(key,examples[key])


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run(int(sys.argv[1]) if len(sys.argv)>1 else 7)
