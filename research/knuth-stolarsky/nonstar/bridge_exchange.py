"""Check the two-site single-exit exchange on live labelled chains. Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement


def holes(ops):
    return tuple(i for i in range(1, len(ops)) if i-1 not in ops[i])


def live(ops):
    used = {len(ops)-1}
    for i in reversed(range(1, len(ops))):
        if i in used:
            used.update(ops[i])
    return len(used) == len(ops)


def generated(depth):
    def walk(v, ops, absent):
        if len(ops) == depth+1:
            if absent == 2 and live(ops):
                yield v, ops
            return
        for a, b in combinations_with_replacement(range(len(ops)), 2):
            n = v[a]+v[b]
            k = absent + (b != len(ops)-1)
            if n > v[-1] and k <= 2:
                yield from walk(v+(n,), ops+((a,b),), k)
    yield from walk((1,), ((),), 0)


def crossing_count(ops, t):
    return sum(j < t for i in range(t, len(ops)) for j in ops[i])


def rewrite(v, ops, t):
    p = max(ops[t])
    exits = [(i, j) for i in range(t+1, len(ops)) for j in ops[i] if p < j < t]
    if len(exits) != 1:
        return None
    (r, j), = exits
    assert j == t-1
    other = list(ops[r])
    other.remove(j)
    S, = other
    # All internal gates feed the only exit and exceed half of v[t-1].
    summands = list(ops[p+1])
    for i in range(p+2, t):
        pair = list(ops[i])
        pair.remove(i-1)
        summands.extend(pair)
    assert len(summands) == t-p and max(summands) <= p
    assert sum(v[j] for j in summands) == v[t-1]
    summands.sort(key=v.__getitem__, reverse=True)
    if S != r-1 and v[S]+v[summands[0]] <= v[r-1]:
        return None
    nv, no = [1], [()]
    new = {0:0}

    def put(a,b):
        n = nv[a]+nv[b]
        assert n > nv[-1]
        nv.append(n)
        no.append((a,b))
        return len(nv)-1

    for i in range(1, len(ops)):
        if p < i < t:
            continue
        if i == r:
            k = new[S]
            for j in summands:
                k = put(k, new[j])
            new[i] = k
        else:
            new[i] = put(*(new[j] for j in ops[i]))
        assert nv[new[i]] == v[i]
    assert len(nv) == len(v) and live(no) and len(holes(no)) < len(holes(ops))
    return tuple(nv), tuple(no)


def aligned(v, ops, t, s):
    """Fold two uses of the same early block against the later fork."""
    if crossing_count(ops, t) != 4 or sum(j < t for j in ops[s]) != 1:
        return None
    j, q = sorted(ops[s])
    assert j == t-1 and q == s-2
    u, old_q = sorted(ops[s-1])
    assert old_q == q and u < j
    p = max(ops[t])
    cut = max(u,p)
    sides = []
    for i in range(cut+1, t):
        a,b = sorted(ops[i])
        assert b == i-1 and a <= p
        sides.append(a)
    new, nv, no = {0:0}, [1], [()]

    def put(a,b):
        n = nv[a]+nv[b]
        assert n > nv[-1]
        nv.append(n)
        no.append((a,b))
        return len(nv)-1

    for i in range(1, len(ops)):
        if cut < i < t:
            continue
        if i == s:
            z = new[s-1] if u == cut else put(new[q],new[cut])
            for j in sides:
                z = put(z,new[j])
            new[i] = z
        else:
            new[i] = put(*(new[j] for j in ops[i]))
        assert nv[new[i]] == v[i]
    assert len(nv) <= len(v) and len(holes(no)) <= 1 and live(no)
    return tuple(nv), tuple(no)


def adjacent(v, ops, t, s):
    """Build the two positive projected chains explicitly; all counts are integers."""
    if s != t+1:
        return False
    residual = list(v[:t])+[0, v[s]]
    coef = [0]*t+[1,0]
    h = lead = zero_minor = 0
    coeff_star = list(v[:max(ops[t])+1])+[v[t]]
    e_index = {i:i for i in range(t)}
    e_index[s] = t
    e_vals = list(v[:t])+[v[s]]
    e_ops = list(ops[:t])+[tuple(e_index[j] for j in ops[s])]
    for k in range(s+1, len(ops)):
        parents = list(ops[k])
        parents.remove(k-1)
        j, = parents
        coef.append(coef[k-1]+coef[j])
        residual.append(residual[k-1]+residual[j])
        assert v[k] == residual[k]+coef[k]*v[t]
        if j == t:
            h += 1
            e_index[k] = e_index[k-1]
        else:
            e_index[k] = len(e_vals)
            e_vals.append(residual[k])
            e_ops.append((e_index[k-1],e_index[j]))
        if not coef[k]:
            lead += 1
        elif not coef[k-1]:
            assert j == t and coef[k] == 1
        elif not coef[j]:
            zero_minor += 1
        else:
            vnew = v[t]*coef[k]
            assert vnew > coeff_star[-1] and vnew-coeff_star[-1] in coeff_star
            coeff_star.append(vnew)
    L = len(ops)-1
    E, Z = residual[-1], v[t]*coef[-1]
    assert h and E+Z == v[-1]
    assert len(e_vals)-1 == L-1-h
    assert len(holes(e_ops)) <= 1 and all(x<y for x,y in zip(e_vals,e_vals[1:]))
    assert len(coeff_star)-1 <= L-3-lead-zero_minor and coeff_star[-1] == Z
    assert Z <= h*E and E <= (v[s] << lead+zero_minor)*coef[-1]
    assert E <= (1+zero_minor)*(v[s] << lead)*coef[-1]
    assert (E+Z).bit_length()-E.bit_length() <= h
    assert (E+Z).bit_length()-Z.bit_length() <= lead+zero_minor+2
    return True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=8)
    args = parser.parse_args()
    total = Counter()
    examples = {}
    for v, ops in generated(args.depth):
        a, b = holes(ops)
        total["all"] += 1
        nc = sum(j < a for i in range(b, len(ops)) for j in ops[i])
        shared = bool(nc)
        total["shared"] += shared
        success = []
        for t in (a,b):
            k = crossing_count(ops, t)
            fixed = rewrite(v, ops, t)
            if k == 3:
                assert fixed is not None
            if fixed:
                success.append(t)
                if shared:
                    tag = "first" if t == a else "second"
                    if k == 3:
                        total["shared with 3 at "+tag] += 1
                    p = max(ops[t])
                    kind = "first gate off predecessor" if p not in ops[p+1] else "ordinary first gate"
                    examples.setdefault((tag, k, kind), (v, ops, fixed[0]))
        if success:
            total["rewritten"] += 1
            total["shared rewritten"] += shared
        joined = aligned(v, ops, a, b)
        if joined:
            total["aligned"] += 1
            total["aligned beyond single exits"] += not success
            if not success:
                examples.setdefault(("aligned",4,"beyond single exit"), (v, ops, joined[0]))
        if (crossing_count(ops, a),crossing_count(ops,b),nc) == (4,4,1):
            assert success or joined
            total["4,4,1"] += 1
        if adjacent(v, ops, a, b):
            total["adjacent"] += 1
        if (crossing_count(ops,a),crossing_count(ops,b),nc) == (4,4,2):
            assert b == a+1
            total["4,4,2"] += 1
    print("Depth", args.depth, dict(total))
    for kind in sorted(examples):
        if (kind[0] == "aligned" or kind[0] == "first" and kind[1] == 3
                or kind[0] == "second" and kind[2] == "first gate off predecessor"):
            print(kind, examples[kind])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
