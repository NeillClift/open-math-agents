"""Replay the first-cut bounds on deterministic normalized two-site circuits."""

from collections import Counter
from itertools import combinations
from random import Random


def bit_floor(n):
    return 1 << (n.bit_length() - 1)


def cap(length, value):
    exponent = length + 1 - value.bit_length()
    assert exponent >= 0
    return 1 << exponent


def normalized(prefix, t, e, m, returns, tail):
    ops = [None] + list(prefix)
    w = len(ops) - 1

    def add(j):
        ops.append((len(ops) - 1, j))
        return len(ops) - 1

    u = add(t)
    add(w)
    for _ in range(e):
        p = add(len(ops) - 1)
    saved = add(u)
    ops.append((p, p))
    add(len(ops) - 1)  # h = 1
    add(saved)
    for _ in range(m):
        x = add(len(ops) - 1)
    v = add(saved)
    if returns:
        add(x)
    for offset in tail:
        add(v + offset)
    return ops


def actual(ops):
    values = [1]
    for a, b in ops[1:]:
        values.append(values[a] + values[b])
        assert values[-1] > values[-2]
    return values


def check_rewrite(ops, values, r, i, empty):
    """Apply empty-link exchange or expand the unique use of z."""
    p, q = ops[r]
    base, side = ops[r-1]
    assert base == r-2
    current = [1]
    position = {0: 0}
    result = [None]

    def add(a, b):
        result.append((a, b))
        current.append(current[a] + current[b])
        assert current[-1] > current[-2]
        return len(current) - 1

    for k, (a, b) in enumerate(ops[1:], 1):
        if empty and k == r:
            first = add(position[r-1], position[p])
            position[k] = add(first, position[q])
        elif empty and k == i:
            position[k] = position[k-1]
        elif not empty and k == r-1:
            continue
        elif not empty and k == i:
            first = add(position[k-1], position[base])
            position[k] = add(first, position[side])
        else:
            position[k] = add(position[a], position[b])
        if not empty or k < r or k >= i:
            assert current[position[k]] == values[k]
    assert len(current) == len(values) and current[-1] == values[-1]
    assert sum(k-1 not in pair for k, pair in enumerate(result[1:], 1)) <= 1


def check(ops, hard_control=False):
    values = actual(ops)
    r, last = [k for k in range(1, len(ops)) if k-1 not in ops[k]]
    assert max(ops[r]) == r-2
    n, length = values[-1], len(ops) - 1
    injections = {}
    for k in range(r+1, length+1):
        older = [j for j in ops[k] if j < r]
        if older:
            assert len(older) == 1 and k-1 in ops[k] and k < last
            injections[k] = older[0]
    count = 2 + len(injections)
    s = length-r-len(injections)
    h = r-1+s
    assert length == h+count-1

    def replay(seed, extra=None, prefix=None):
        """Independently reconstruct the chronological scaled scalar chain."""
        start = (1 if prefix is None else values[prefix])
        coeff = [0]*(r+1)
        chain = [1] if prefix is None else values[:prefix+1]
        holes = H = 0
        coeff[r] = start if seed == r else 0
        for k in range(r+1, length+1):
            a, b = ops[k]
            if k == seed:
                v = start
            elif k == extra:
                side = values[injections[k]]
                assert side in chain and coeff[k-1] == chain[-1]
                v = coeff[k-1] + side
                chain.append(v)
            elif k in injections:
                v = coeff[k-1]
            else:
                v = coeff[a] + coeff[b]
                if min(coeff[a], coeff[b]) == 0:
                    H += 1
                    assert v in (0, chain[-1])
                else:
                    assert coeff[a] in chain and coeff[b] in chain
                    holes += chain[-1] not in (coeff[a], coeff[b])
                    assert v > chain[-1]
                    chain.append(v)
            coeff.append(v)
        assert len(chain)-1 == (prefix or 0) + s-H + int(extra is not None)
        assert chain[-1] == coeff[-1] and holes <= 1
        return coeff[-1], H

    C, zero = replay(r)
    assert zero == 0
    z = values[r-1]
    A = z*C
    K = bit_floor(A)
    D = cap(h, A)
    M = values[r]*C
    assert A < M < 2*A and cap(h, M) <= D
    total = M
    links = {}
    certificate_cost = cap(h, M)
    rewrite = False
    for i, j in injections.items():
        T, H = replay(i)
        w = sum(ops[k] == (k-1, k-1) for k in range(r+1, i))
        d = H-w
        c = r-1-j+d
        Y = values[j]*T
        Q = Y << w
        assert d >= 0 and T << w <= C <= T << H
        assert Q <= A <= Q << c
        assert replay(i, prefix=j) == (Y, H)
        single_cap = cap(j+s-H, Y)
        assert single_cap == cap(h-c, Q) <= D
        if c and single_cap == D:
            assert Q << c < 2*K
        if c == 0:
            assert Q == A
            if w == 0:
                check_rewrite(ops, values, r, i, True)
                rewrite = True
        links[i] = (Y, T, w, d, c, H, single_cap)
        certificate_cost += single_cap
        total += Y
    assert total == n
    assert n.bit_count() <= cap(length, n)
    z_uses = [i for i, j in injections.items() if j == r-1]
    assert z_uses
    if len(z_uses) == 1:
        check_rewrite(ops, values, r, z_uses[0], False)
        rewrite = True
    nested = 0
    best = certificate_cost
    for i, i2 in combinations(injections, 2):
        Y, T, w, d, c, H, _ = links[i]
        Y2, T2, _, d2, _, _, _ = links[i2]
        assert d <= d2 and T >= T2
        if injections[i] >= injections[i2]:
            paired, H2 = replay(i, i2, injections[i])
            assert H == H2 and paired == Y+Y2 and Y >= Y2
            pair_cap = cap(h-c+1, paired << w)
            assert pair_cap == cap(injections[i]+s-H+1, paired)
            if Y == Y2:
                pair_cap = min(pair_cap, links[i][-1], links[i2][-1])
            best = min(best, certificate_cost-links[i][-1]-links[i2][-1]+pair_cap)
            nested += 1
    if count >= 7 or n < 4*K:
        assert certificate_cost <= cap(length, n)
    if not rewrite and best > cap(length,n):
        assert count == 4 and len(z_uses) == 2 and 4*K <= n < 8*K
        p = values[r-2]
        v_index = ops[r-1][1]
        v = values[v_index]
        assert 3*K < 2*p*C and p > 3*v
        expanded = cap(h,M)
        for i in z_uses:
            T, H = links[i][1], links[i][5]
            expanded += cap(r-2+s-H,p*T) + cap(v_index+s-H,v*T)
        if expanded > cap(length,n):
            assert values[r] == 2*p and values[r-3]*2 == p
            first, i = z_uses
            Y, T, _, _, _, H, _ = links[i]
            assert Y == z*T and 4*C > (3*T)<<H
            base = [0]*r + [1]
            for k in range(r+1,i+1):
                a, b = ops[k]
                base.append(base[k-1] if k in injections else base[a]+base[b])
            m = i-r-2
            assert base[i] == 1 << m
            for k in range(r+1,i):
                if k in injections:
                    continue
                ok = ops[k] == (k-1,k-1)
                assert ok or (k == first+1 and sorted(ops[k]) == [k-2,k-1])
            returns = [(k,j) for k in range(i+1,length+1) for j in ops[k] if j<i]
            assert len(returns) == H-m <= 1
            for k,j in returns:
                assert k == i+1 and (j == i-1 or (i == first+1 and j == i-2))
    if hard_control:
        assert not rewrite and certificate_cost == best == expanded == 320
        assert n == 274084810 and cap(length,n) == 256
        assert returns == [(14,12)]
    return count, nested, values, A, K, certificate_cost, cap(length, n)


def sample(rng):
    j = rng.randrange(5, 13)
    side = rng.randrange(j-1)
    q = rng.randrange(side+1, j+1)
    prefix = [(k,k) for k in range(j)] + [(j,side), (j,q)]
    r = len(prefix)
    # Make the skipped vertex live; vary chronologically internal gates,
    # true doublings, repeated injections and their lower endpoints.
    for _ in range(rng.randrange(3)):
        prefix.append((len(prefix),len(prefix)))
    prefix.append((len(prefix),r-1))
    for _ in range(rng.randrange(1,10)):
        k = len(prefix)
        mode = rng.randrange(5)
        older = (k, r-1, rng.randrange(r), rng.randrange(r,k+1), max(r,k-1))[mode]
        prefix.append((k,older))
    t = rng.choice((len(prefix)-1, len(prefix)-1, r-1, rng.randrange(len(prefix))))
    e, m = rng.randrange(1,7), rng.randrange(1,8)
    returns = bool(rng.randrange(2))
    tail = tuple(rng.randrange(k+1+int(returns)) for k in range(rng.randrange(8)))
    return prefix, t, e, m, returns, tail


def main():
    rng = Random(20261208)
    histogram = Counter()
    pairs = 0
    witness = None
    for _ in range(6000):
        prefix, t_index, e, m, returns, tail = sample(rng)
        ops = normalized(prefix,t_index,e,m,returns,tail)
        k, paired, values, A, K, sumcap, allowance = check(ops)
        histogram[k] += 1
        pairs += paired
        i = len(prefix)
        n, w, t = values[-1], values[i], values[t_index]
        # Coefficient Q is produced by the star terminal replay from X=V=1.
        tail_values = [1,2] if returns else [1]
        for j in tail:
            tail_values.append(tail_values[-1]+tail_values[j])
        Q = tail_values[-1]
        U, u = 2*w+t, w+t
        right_K = bit_floor(n) >> (e+m+3)
        if (witness is None and i>12 and 4<k<7 and not returns and e!=m and m>3
                and 3*right_K<2*U*Q and 5*U*Q<8*right_K
                and u*Q<right_K and (t*Q) << (i-t_index) < right_K
                and ((U<<e)+u)*Q < right_K<<(e+1)):
            witness = (prefix,values[:i+1],t_index,e,m,tail,n,k,U*Q,right_K,A,K,
                       sumcap,allowance)
    assert witness is not None
    print("Circuits by first crossing count:", sorted(histogram.items()))
    print("Nested pairs checked:", pairs)
    print("Narrow-band control:", witness)
    prefix = [(k,k) for k in range(6)] + [
        (6,0),(6,6),(8,8),(9,7),(10,10),(11,11),(12,7),(13,12),(14,13)]
    hard = normalized(prefix,14,1,7,True,(1,1,0,3,3))
    check(hard,hard_control=True)
    print("Four-crossing structural control: 274084810, three costs 320 against 256")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions when running this checker.")
    main()
