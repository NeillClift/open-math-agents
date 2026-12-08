"""Exact first-return interval models of addition DAGs. Python 3.10+."""
from fractions import Fraction
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from functools import lru_cache


def from_values(values):
    ops = [()]
    for i, x in enumerate(values[1:], 1):
        choices = [(a, b) for a, b in combinations_with_replacement(range(i), 2)
                   if values[a] + values[b] == x]
        assert choices
        ops.append(max(choices, key=lambda ab: (max(ab) == i-1, ab)))
    return tuple(ops)


def usual_spines(ops):
    @lru_cache(None)
    def paths(i):
        if i == 0:
            return [(0,)]
        return [p + (i,) for j in sorted(set(ops[i])) for p in paths(j)]
    return paths(len(ops)-1)


def tables(ops, path):
    variables = set(path)
    transfer = []
    for i, parents in enumerate(ops):
        t = Counter()
        for j in parents:
            if j in variables:
                t[j] += 1
            else:
                t.update(transfer[j])
        transfer.append(t)
    return [transfer[i] for i in path]


def eval_model(ops, path, contraction=False, check=False, weights=None):
    matrix = tables(ops, path)
    e = [0]
    normalized = [Fraction(1)]
    parts = []
    F = 0
    for i in range(1, len(path)):
        coefficient = matrix[i][path[i-1]]
        assert coefficient > 0
        if weights is not None:
            d = weights[i-1]
        elif contraction:
            d = coefficient.bit_length() - 1
        else:
            d = int(ops[path[i]][0] == ops[path[i]][1])
            assert path[i-1] in ops[path[i]]
        assert 0 <= d and coefficient >= 1 << d
        e.append(e[-1] + d)
        row = []
        y = normalized[-1] if check else 0
        for j in range(i):
            c = matrix[i][path[j]]
            if j == i-1:
                c -= 1 << d
            if not c:
                continue
            shift = e[i]-e[j]
            integer = c >> shift
            rem = c - (integer << shift)
            F += integer + rem.bit_count()
            if check:
                y += Fraction(c, 1 << shift)*normalized[j]
                row += [(j,0)]*integer + [(j,shift-b) for b in range(rem.bit_length()) if rem & (1<<b)]
        if check:
            parts.append(row)
            normalized.append(y)
    if check:
        values = [1]
        for a,b in ops[1:]:
            values.append(values[a]+values[b])
        assert all(y*(1<<E)==values[v] for v,E,y in zip(path,e,normalized))
        # Recompute independence mass using the disjoint-jump recurrence.
        P = [Fraction(1)]
        for row in parts:
            P.append(P[-1]+sum((P[j]*Fraction(1,1<<w) for j,w in row),Fraction()))
        assert P==normalized
    return F+e[-1],F,e[-1],parts


def best(ops, all_subpaths=False, check=False):
    paths=usual_spines(ops)
    if all_subpaths:
        paths={(p[0],)+tuple(p[i+1] for i in range(len(p)-2) if m&(1<<i))+(p[-1],)
               for p in paths for m in range(1<<(len(p)-2))}
    return min((eval_model(ops,p,all_subpaths,check)[:3], p) for p in paths)


def generated(L):
    def visit(values,ops):
        if len(ops)==L+1:
            seen={len(ops)-1}
            for i in range(len(ops)-1,0,-1):
                if i in seen:
                    seen.update(ops[i])
            if len(seen)==len(ops) and any(i-1 not in ops[i] for i in range(1,len(ops))):
                yield values,ops
            return
        for i,j in combinations_with_replacement(range(len(ops)),2):
            n=values[i]+values[j]
            if n>values[-1]:
                yield from visit(values+(n,),ops+((i,j),))
    yield from visit((1,),((),))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--depth',type=int)
    parser.add_argument('--extended',action='store_true')
    args=parser.parse_args()
    if args.depth:
        total=Counter()
        failures=[]
        for values,ops in generated(args.depth):
            (cost,F,E),p=best(ops,check=True)
            if cost>args.depth and args.extended:
                (cost,F,E),p=best(ops,all_subpaths=True,check=True)
            total[cost-args.depth]+=1
            if cost>args.depth and len(failures)<2:
                failures.append((values,ops,cost,p))
        print('depth',args.depth,'all live nonstar parent-labelled chains',sum(total.values()),sorted(total.items()),'examples failing',failures,flush=True)
    else:
        for values in [(1,2,4,8,9,12,21),(1,2,4,8,9,12,21,23),
                       (1,2,4,6,12,13,24,48,96,192,384,768,781,1562,3124,6248,12496,12509),
                       (1,2,4,8,16,17,32,64,128,256,512,1024,1041,2082,4164,8328,8345,12509)]:
            ops=from_values(values)
            result,p=best(ops, check=True)
            print(values,'cost,F,E',result,'spine',tuple(values[i] for i in p),'ops',ops,'intervals',eval_model(ops,p,check=True)[3],flush=True)
