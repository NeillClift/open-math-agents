"""Controls for the adjacent-binade test and the qualification on the spine."""
from itertools import product
from suffix_layers import endpoint_circuit, propagate, physical_cap


def check_adjacent(prefix, y_index):
    count = 0
    eligible = 0
    i = len(prefix)
    source = propagate([None]+prefix,[1])
    y,t,w = source[y_index], source[-2], source[-1]
    assert w == t+y
    delta = i-1-y_index
    for e,m,ret,tail in product((1,2,4),(1,2,4,8),(False,True),((),(0,1,1))):
        ops = endpoint_circuit(prefix,i-1,e,1,m,ret,tail)
        length = len(ops)-1
        n = propagate(ops,[1])[-1]
        def project(w_in,t_in):
            seeds = [0]*(i+1)
            seeds[i],seeds[i-1] = w_in,t_in
            raw = propagate(ops,seeds)
            seq = [1]
            misses = 0
            for s in range(i+1,len(ops)):
                a,b = ops[s]
                if min(raw[a],raw[b]) == 0:
                    assert raw[s] <= seq[-1]
                    continue
                assert raw[a] in seq and raw[b] in seq and raw[s] > seq[-1]
                misses += seq[-1] not in (raw[a],raw[b])
                seq.append(raw[s])
            assert misses <= 1
            return seq[-1],len(seq)-1
        # Starting with equal formal inputs gives 2 then 3; suppressing the
        # smaller input gives 1 then 2. All later choices are replayed.
        both,steps_both = project(1,1)
        high,steps_high = project(1,0)
        assert steps_both == length-i and steps_high == length-i-1
        a,b = t*both,y*high
        assert a+b == n and (b << (delta+1)) > a
        count += 1
        if a.bit_length() == n.bit_length():
            quota = physical_cap(n,length)
            assert 2*physical_cap(a,i-1+steps_both) <= quota
            assert 2*physical_cap(b,y_index+steps_high) <= quota
            eligible += 1
    return count,eligible


def check_grouped_tail():
    in_band = equal_runs = grouped = 0
    prefix = [(0,0),(1,0),(1,1),(3,2),(4,4),(5,2),(6,4)]
    vals = propagate([None]+prefix,[1])
    w,t = vals[-1],vals[-2]
    i = len(prefix)
    U,u = 2*w+t,w+t
    for e,m,ret in product(range(1,11),range(1,11),(False,True)):
        for tail in ((),(0,),(1,1,0,3,3),(0,1,1)):
            if not ret and any(a>p for p,a in enumerate(tail)):
                continue
            F,H = [(1,0)],[(1,0),(1,1)]
            coeff = H if ret else F
            for p in tail:
                f0,h0 = coeff[-1]
                f1,h1 = coeff[p]
                coeff.append((f0+f1,h0+h1))
            f,b = coeff[-1]
            q = f+b
            ops = endpoint_circuit(prefix,i-1,e,1,m,ret,tail)
            n = propagate(ops,[1])[-1]
            D = e+m+3
            K = 1 << (n.bit_length()-1-D)
            if not (3*K < 2*U*q and 5*U*q < 8*K and u*q<K):
                continue
            in_band += 1
            V0,R = (5*U*q) << (e+m), ((U*f)<<e)+((u*q)<<m)+u*f
            assert V0+R == n and V0 < K << D
            carries = V0.bit_count()+R.bit_count()-n.bit_count()
            assert carries >= n.bit_length()-R.bit_length() >= min(e,m)+2
            if e != m:
                continue
            equal_runs += 1
            zseq = [U+u]
            if ret:
                zseq.append(zseq[-1]+u)
            for p in tail:
                zseq.append(zseq[-1]+zseq[p])
            Z = zseq[-1]
            assert Z == U*f+u*q and n == V0+(Z<<e)+u*f
            if not ret:
                assert Z >= 2*K
            if Z >= 2*K:
                grouped += 1
                L = len(ops)-1
                budget = physical_cap(n,L)
                assert 4*physical_cap(Z,i+3+len(zseq)-1) <= budget
    assert in_band and equal_runs and grouped
    print("Low-band replays, equal runs, successful grouped bounds:",in_band,equal_runs,grouped)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    prefix = [(0,0),(1,0),(1,1),(3,2),(4,0),(5,1),(6,6),(7,5),(8,8),(9,9)]
    values = propagate([None]+prefix,[1])
    assert values == [1,2,3,4,7,8,10,20,28,56,112]
    assert values[7]-values[6] > values[5] and 16*112 > 11*(8*20)
    total,covered = check_adjacent(prefix[:8],5)
    assert 0 < covered < total
    print("Adjacent scalar replays:",total,"same-binade certificates:",covered)
    print("Confirmed the later increment 10 at y=8, t=20, w=112.")
    check_grouped_tail()
