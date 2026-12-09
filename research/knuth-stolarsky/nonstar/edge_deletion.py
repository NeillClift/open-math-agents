"""Replay the edge-contribution and two-cut deletion lemmas on labelled chains."""
from argparse import ArgumentParser
from collections import Counter
from random import Random

from bridge_exchange import crossing_count, generated, holes, live, rewrite


def eval_chain(ops):
    vals = [1]
    for a, b in ops[1:]:
        vals.append(vals[a] + vals[b])
    return vals


def valid_values(values):
    seen = set()
    for x in sorted(set(values)):
        if x != 1 and not any(x-y in seen for y in seen):
            return False
        seen.add(x)
    return 1 in seen


def backward(ops):
    paths = [0]*len(ops)
    paths[-1] = 1
    for r in reversed(range(1, len(ops))):
        for j in ops[r]:
            paths[j] += paths[r]
    return paths


def edge(values, ops, r, side, paths):
    j = ops[r][side]
    n0 = list(values[:r]) + [values[ops[r][1-side]]]
    c = [0]*r + [1]
    suppressed = 0
    for a, b in ops[r+1:]:
        n0.append(n0[a]+n0[b])
        c.append(c[a]+c[b])
        suppressed += min(c[a], c[b]) == 0
        assert n0[-1] <= values[r-1]*(1 << suppressed)*max(1, c[-1])
    D = values[j]*c[-1]
    assert D == values[j]*paths[r] and D+n0[-1] == values[-1]
    L = len(ops)-1
    n0values = {v for v in n0 if v <= n0[-1]}
    assert len(n0values)-1 <= L-1 and valid_values(n0values)
    if D:
        subchain = set(values[:j+1]) | {values[j]*v for v in c if 0 < v <= c[-1]}
        q = r-1-j+suppressed
        assert valid_values(subchain) and max(subchain) == D
        assert len(subchain)-1 <= L-1-q
        assert n0[-1] <= D << q


def shared_deletions(values, ops):
    first, last = holes(ops)
    cut = min(crossing_count(ops, first), crossing_count(ops, last))
    if cut <= 3:
        return None
    paths = backward(ops)
    eligible = []
    for r in range(last+1, len(ops)):
        for j in ops[r]:
            if j < first:
                eligible.append((values[j]*paths[r], r, j))
    need = cut-3
    if len(eligible) < need:
        return None
    take = sorted(eligible)[:need]
    margin = values[-1]-(1 << (values[-1].bit_length()-1))
    if sum(weight for weight, _, _ in take) > margin:
        return None
    removed = {r for _, r, _ in take}
    new = [()]
    remap = [0]
    for i, pair in enumerate(ops[1:], 1):
        if i in removed:
            remap.append(remap[i-1])
        else:
            new.append(tuple(remap[k] for k in pair))
            remap.append(len(new)-1)
    nv = eval_chain(new)
    assert all(x < y for x, y in zip(nv, nv[1:]))
    assert nv[-1] == values[-1]-sum(w for w, _, _ in take)
    assert nv[-1].bit_length() == values[-1].bit_length()
    assert min(crossing_count(new, t) for t in (first,last)) == 3
    # Filtering to the ancestors of the new target might remove a hole.
    used = {len(new)-1}
    for i in reversed(range(1, len(new))):
        if i in used:
            used.update(new[i])
    idx = {old: i for i,old in enumerate(sorted(used))}
    reduced = [tuple(idx[j] for j in new[i]) for i in sorted(used)]
    hh = holes(reduced)
    assert len(hh) < 2 or any(crossing_count(reduced,t) == 3 for t in hh)
    return take, nv[-1]


def main():
    parser = ArgumentParser()
    parser.add_argument("--depth", type=int, default=8)
    args = parser.parse_args()
    rng = Random(1701)
    occurrences = dead = 0
    for _ in range(1800):
        L = rng.randrange(4, 26)
        ops, v = [()], [1]
        for i in range(1,L+1):
            choices = [(a,b) for b in range(i) for a in range(b+1) if v[a]+v[b] > v[-1]]
            a,b = rng.choice(choices)
            ops.append((a,b))
            v.append(v[a]+v[b])
        paths = backward(ops)
        for r in range(1,L+1):
            for side in range(2):
                edge(v,ops,r,side,paths)
                occurrences += 1
                dead += paths[r] == 0
    print("Checked parent occurrences (including dead):",occurrences, dead)
    total = Counter()
    example = None
    score = (-1, -1)
    for vals, ops in generated(args.depth):
        total["two-hole live"] += 1
        result = shared_deletions(vals, ops)
        if result is None:
            continue
        take, projected = result
        total["certified by deleting shared edges to reach three"] += 1
        if all(rewrite(vals,ops,t) is None for t in holes(ops)):
            total["also missed by single-exit exchange"] += 1
            cuts = tuple(crossing_count(ops,t) for t in holes(ops))
            key = (len(take), vals[-1].bit_count())
            if key > score:
                score = key
                example = vals, ops, cuts, take, projected
    print("Depth:",args.depth, dict(total))
    print("Example:", example)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
