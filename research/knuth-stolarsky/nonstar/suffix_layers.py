"""Verify the coupled projections through the first missing predecessor.

The numerical checks illustrate the proof, whose prefix and suffix lengths
are unrestricted. Run Python 3.10+ with assertions enabled.
"""
from itertools import product


def endpoint_circuit(prefix, t, e, h, m, returns, tail):
    parents = [None] + prefix[:]
    w = len(prefix)

    def plus(older):
        parents.append((len(parents) - 1, older))
        return len(parents) - 1

    u = plus(t)
    plus(w)
    for _ in range(e):
        p = plus(len(parents) - 1)
    save = plus(u)
    parents.append((p, p))
    for _ in range(h):
        plus(len(parents) - 1)
    plus(save)
    for _ in range(m):
        x = plus(len(parents) - 1)
    v = plus(save)
    if returns:
        plus(x)
    for j in tail:
        assert v+j < len(parents)
        plus(v+j)
    return parents


def propagate(parents, values):
    for a,b in parents[len(values):]:
        values.append(values[a]+values[b])
    return values


def physical_cap(value, length):
    assert 0 < value <= 1 << length
    return 1 << (length - value.bit_length() + 1)


def check(parents):
    values = propagate(parents, [1])
    assert all(a<b for a,b in zip(values, values[1:]))
    holes = [s for s in range(1,len(values)) if s-1 not in parents[s]]
    assert len(holes)==2
    r, last = holes
    j = max(parents[r])
    b = r-j-1
    p = values[j]
    n = values[-1]
    L = len(parents)-1
    budget = physical_cap(n,L)
    assert b>=1
    base = values[:r+1]
    base[j+1:r] = [p]*b
    propagate(parents,base)
    nstar = base[-1]
    assert nstar<=n<2*nstar
    assert all(base[k]>base[k-1] for k in range(r+1,len(base)))
    # Explicitly rebuild the compressed base chain and each indicator chain.
    base_sequence = values[:j+1]+base[r:]
    assert len(base_sequence)==L-b+1
    for k in range(j+1,len(base_sequence)):
        x = base_sequence[k]
        old = k+b
        if old==last:
            assert x//2 in base_sequence[:k] and x%2==0
        else:
            assert x-base_sequence[k-1] in base_sequence[:k]
    caps = [physical_cap(nstar,L-b)]
    terms = [nstar]
    for layer in range(1,b+1):
        s = j+layer
        a,z = parents[s]
        assert s-1 in (a,z)
        l = z if a==s-1 else a
        assert l<j
        v = values[l]
        c = [int(s<=k<r) for k in range(r+1)]
        propagate(parents,c)
        if c[-1]==0:
            continue
        seq = [1]
        H=0
        for k in range(r+1,L+1):
            a,z = parents[k]
            if c[a]*c[z] == 0:
                H+=1
            else:
                assert c[k]>seq[-1]
                if k!=last:
                    assert c[k]-seq[-1] in seq
                else:
                    assert c[a] in seq and c[z] in seq
                seq.append(c[k])
            assert values[k] <= (2*p<<H)*max(1,c[k])
        assert seq[-1]==c[-1] and len(seq)-1==L-r-H
        value=v*c[-1]
        termcap=physical_cap(value,l+L-r-H)
        assert termcap*(1<<b)<=budget
        terms.append(value)
        caps.append(termcap)
    assert sum(terms)==n
    assert sum(x.bit_count() for x in terms)<=sum(caps)
    assert caps[0]*(1<<b)<=2*budget
    return b,n,budget,terms,caps


def controls():
    count=0
    examples={}
    for d in (3,5,11):
        powers=[(j,j) for j in range(d)]
        for b,large in product((1,2,3),(False,True)):
            # Try small increments as well as a total close to p.
            prefix=powers+[(d+j, d-1-j if large else j%2) for j in range(b)]
            prefix.append((d,d))
            r=len(prefix)
            # Use every skipped value, then mix two neighbouring live entries.
            for j in range(1,b+1):
                prefix.append((len(prefix),d+j))
            prefix.append((len(prefix),len(prefix)-1))
            for t,e,h,m,rt in product((d+1,r,len(prefix)-1),(1,2,3),(1,2,3),
                                      (1,2,4),(False,True)):
                tail=(0,1,1) if rt else (0,0)
                parents=endpoint_circuit(prefix,t,e,h,m,rt,tail)
                size,n,budget,terms,caps=check(parents)
                count+=1
                if size>=2:
                    assert sum(caps)<=budget
                dropped = terms[0].bit_length()!=n.bit_length()
                key=(size,dropped)
                if d==11 and t==len(prefix)-1 and key not in examples:
                    examples[key]=(d,b,large,t,e,h,m,rt,n,budget,terms,caps)
    return count,examples


def one_entry_joint(parents):
    values=propagate(parents,[1])
    r,last=[k for k in range(1,len(values)) if k-1 not in parents[k]]
    j=max(parents[r])
    assert r==j+2
    l=min(parents[r])
    q,p=values[l],values[j]
    v=values[j+1]-p
    base=propagate(parents,values[:j+1]+[p,p])
    inc=propagate(parents,[0]*(j+1)+[v,q])
    assert all(x==y+z for x,y,z in zip(values[r:],base[r:],inc[r:]))
    seq=values[:l+1]
    assert seq[-1]==q and v in seq and v<q
    H=0
    for k in range(r+1,len(values)):
        a,b=parents[k]
        if inc[a]*inc[b]==0:
            H+=1
            assert inc[k]==seq[-1]
        else:
            assert inc[k]>seq[-1]
            if k==last:
                assert inc[a] in seq and inc[b] in seq
            else:
                assert inc[k]-seq[-1] in seq
            seq.append(inc[k])
        assert values[k]*v<=(p+v)*inc[k]<<H
    L=len(parents)-1
    assert len(seq)-1==l+L-r-H
    n=values[-1]
    budget=physical_cap(n,L)
    caps=[physical_cap(base[-1],L-2),physical_cap(inc[-1],len(seq)-1)]
    ok=(p+v)<=v<<(j+1-l)
    if ok:
        assert all(c*2<=budget for c in caps)
    return ok,n,budget,base[-1],inc[-1],caps


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    count,examples=controls()
    print("Verified labelled projections:",count)
    for key in sorted(examples):
        print(key,examples[key])
    prefix=[(j,j) for j in range(11)] + [(11,10),(12,8),(11,11),(14,12),(15,13),(16,15)]
    example=check(endpoint_circuit(prefix,16,1,1,4,True,(1,1,0,3,3)))
    assert example==(2,149063680,256,[119877632,26675200,2510848],[128,64,32])
    print("Two-entry example with binade drop:", example)
    # 1 2 4 8 16 32 64 128 192 224 / 228 240.
    prefix=[(k,k) for k in range(7)]+[(7,6),(8,5),(9,2),(9,4),
                                         (11,10),(12,10),(13,12)]
    rows=0
    for t,e,h,m,rt in product((2,10,11,13),range(1,5),range(1,5),range(1,6),(False,True)):
        ports=endpoint_circuit(prefix,t,e,h,m,rt,(0,1,1) if rt else (0,0))
        assert one_entry_joint(ports)[0]
        rows+=1
    print("One-entry joint checks:",rows)
    ports=endpoint_circuit(prefix,13,2,1,4,True,(0,1,1))
    print("One-entry joint example:",one_entry_joint(ports))
