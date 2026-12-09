"""Verify labelled inlet exchanges on small live circuits. Python 3.10+."""
from collections import Counter
from itertools import product


def run(g):
    val = [1]
    for i,(a,b) in enumerate(g,1):
        assert 0 <= a < i and 0 <= b < i
        v = val[a]+val[b]
        assert v > val[-1]
        val.append(v)
    return val


def holes(g):
    return {i for i,ab in enumerate(g,1) if i-1 not in ab}


def live(g):
    seen = {len(g)}
    for i in range(len(g),0,-1):
        if i in seen:
            seen.update(g[i-1])
    return len(seen) == len(g)+1


def up(g, a, b):
    g.append((a,b))
    return len(g)


def fork(g,U,v):
    P = up(g,U,U)
    S = up(g,P,v)
    twice = up(g,P,P)
    T = up(g,twice,S)
    X = up(g,T,T)
    return up(g,X,S)


def blocks(g,p,remaining):
    if remaining == 0:
        return
    val = run(g)
    for a in range(len(val)):
        for b in range(a+1):
            v = val[a]+val[b]
            if val[-1] < v < 2*val[p]:
                out = g+[(a,b)]
                yield out
                yield from blocks(out,p,remaining-1)


def spine(g,k,p):
    path = []
    while k>p:
        path.append(k)
        a,b = g[k-1]
        assert min(a,b) <= p
        k = max(a,b)
    return path


def expand(g,k,saved):
    # The original value k is a positive sum of these surviving indices.
    if k in saved:
        return [saved[k]]
    a,b = g[k-1]
    return expand(g,a,saved)+expand(g,b,saved)


def ingress(pre,p,a,sides,counters,examples):
    old = list(pre)
    w = len(old)
    c = up(old,p,a)
    for j in sides:
        up(old,len(old),j)
    v = len(old)
    U = up(old,v,w)
    fork(old,U,v)
    if not live(old):
        return
    val = run(old)
    assert val[w] < val[v] < 2*val[w] and max(val[p+1:w+1]) < 2*val[p]
    cross = [j for j in sides if j>p]
    assert len(cross) <= 1
    retained = set(spine(old,cross[0],p)) if cross else set()
    out = list(old[:p])
    save = {j:j for j in range(p+1)}
    for j in sorted(retained):
        l,r = old[j-1]
        save[j] = up(out,save[l],save[r])
    if cross:
        # Rotate the single addition of the old bypassed z to the front.
        k = up(out,save[cross[0]],save[p])
        k = up(out,k,save[a])
    else:
        k = up(out,save[p],save[a])
    for j in sides:
        if j <= p:
            k = up(out,k,save[j])
    newv = k
    for j in expand(old,w,save):
        k = up(out,k,j)
    newU = k
    fork(out,newU,newv)
    new = run(out)
    assert (new[newv],new[newU],new[-1]) == (val[v],val[U],val[-1])
    assert len(out) <= len(old) and len(holes(out)) < len(holes(old))
    kind = ('no extra use' if not cross else 'z on w spine'
            if cross[0] in spine(old,w,p) else 'z off w spine')
    counters[kind] += 1
    if any(p < k <= w for k in holes(old)):
        counters[kind+' with bypass hole'] += 1
        if kind not in examples:
            examples[kind] = (val,new)


def optional(pre,p,a,counters,examples):
    # Here the hole itself is U. All bypassed gates enter the rest only
    # through the single use of v at S=P+v.
    old = list(pre)
    v = len(old)
    U = up(old,p,a)
    fork(old,U,v)
    if not live(old):
        return
    val = run(old)
    out = list(pre[:p])
    seed = up(out,p,a)
    P = up(out,seed,seed)
    k = P
    for j in expand(old,v,{j:j for j in range(p+1)}):
        k = up(out,k,j)
    S = k
    twice = up(out,P,P)
    T = up(out,twice,S)
    X = up(out,T,T)
    up(out,X,S)
    new = run(out)
    assert (new[seed],new[S],new[-1]) == (val[U],val[U+2],val[-1])
    assert len(out) <= len(old) and len(holes(out)) < len(holes(old))
    counters['optional U'] += 1
    if any(p < k <= v for k in holes(old)):
        counters['optional U with bypass hole'] += 1
        if 'optional U' not in examples:
            examples['optional U'] = (val,new)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    counters = Counter()
    examples = {}
    for initial in ([(0,0),(1,0),(2,1)],[(0,0),(1,0),(2,1),(3,2)]):
        p = len(initial)
        for pre in blocks(initial,p,4):
            val = run(pre)
            w = len(pre)
            for a in range(p+1):
                c = val[p]+val[a]
                if c <= val[w]:
                    continue
                optional(pre,p,a,counters,examples)
                cands = [j for j in range(w) if val[j] < 2*val[w]-c]
                for sides in [()]+[(j,) for j in cands]+list(product(cands,repeat=2)):
                    if c+sum(val[j] for j in sides)<2*val[w]:
                        ingress(pre,p,a,sides,counters,examples)
    assert {'no extra use','z on w spine','z off w spine','optional U'} == set(examples)
    print('Exact inlet and optional-gate checks:',dict(sorted(counters.items())))
    for kind,(old,new) in sorted(examples.items()):
        print(kind,'with a bypass hole:',old,'->',new)


if __name__ == '__main__':
    main()
