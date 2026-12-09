"""Compare arbitrary-rank physical chains with global deletion/link on the marked graph.

Python 3.10+, assertions enabled. Only the graph evaluator knows about root
prerequisites. The integer-chain evaluator knows only labelled additions.
"""
from functools import cache
from random import Random


def chain(segments, forks):
    values = [1]
    parents = []

    def add(i, j):
        value = values[i] + values[j]
        assert value > values[-1]
        values.append(value)
        parents.append((i, j))
        return len(values) - 1

    def shift(i, count):
        for _ in range(count):
            i = add(i, i)
        return i

    v = x = 0
    for k, ops in enumerate(segments):
        local = {-1: x, 0: v}
        for end, minor in enumerate(ops, 1):
            assert -1 <= minor < end and (minor >= 0 or (end == 1 and k))
            local[end] = add(local[end-1], local[minor])
        U = local[len(ops)]
        if k == len(forks):
            break
        e, q, d, reuse = forks[k]
        if reuse:
            assert ops and ops[-1] != len(ops)-1
        u = local[len(ops)-1] if reuse else U
        p = shift(U, e)
        s = add(p, u)
        z = shift(p, q)
        t = add(z, s)
        x = shift(t, d)
        v = add(x, s)

    assert sum(i not in pair for i, pair in enumerate(parents)) == len(forks)
    live = {len(parents)}
    for i in range(len(parents), 0, -1):
        if i in live:
            live.update(parents[i-1])
    assert len(live) == len(values)
    return values[-1], len(parents)


def graph(segments, forks):
    weights, neighbors, children = [], [], []

    def vertex(w):
        weights.append(w)
        neighbors.append(0)
        children.append(0)
        return len(weights)-1

    def conflict(a, b):
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a

    norm = sum(e+q+d for e,q,d,_ in forks)
    sizes = []
    previous_child = None
    twins = 0
    for k, ops in enumerate(segments):
        local = []
        for end, minor in enumerate(ops,1):
            if minor == end-1:
                norm += 1
                continue
            sites = set(range(minor+1, end+1))
            w = sum(j > 0 and ops[j-1] == j-1 for j in sites)
            i = vertex(w)
            for site_set, other in local:
                if sites & site_set:
                    conflict(i, other)
            local.append((sites,i))
        left = [i for ss,i in local if 0 in ss]
        right = [i for ss,i in local if len(ops) in ss] if ops else []
        assert len(left) <= 1 and len(right) <= 1
        if left:
            assert previous_child is not None
            conflict(previous_child, left[0])
        if k < len(forks):
            e, q, d, reuse = forks[k]
            root = vertex(q)
            left_child = vertex(e)
            previous_child = vertex(d)
            children[root] = (1 << left_child) | (1 << previous_child)
            if reuse:
                assert len(right) == 1
                conflict(right[0], left_child)
                if left == right:
                    assert len(ops) == 1 and ops[0] == -1
                    twins += 1
        sizes.append(len(local))

    @cache
    def total(available):
        if not available:
            return 1 << norm
        bit = available & -available
        i = bit.bit_length()-1
        rest = available ^ bit
        drop = total(rest & ~children[i])
        keep = total(rest & ~neighbors[i])
        scale = 1 << weights[i]
        assert keep % scale == 0
        return drop + keep // scale

    n = total((1 << len(weights))-1)
    assert len(weights) == 3*len(forks) + sum(sizes)
    return n, norm + len(weights), twins


def generate(rank, rng, mode):
    segments, forks = [], []
    for k in range(rank+1):
        if mode == "twins" and 0 < k < rank:
            ops = [-1]
        elif mode == "empty" and 0 < k < rank:
            ops = []
        else:
            ops = []
            for i in range(1,rng.randrange(9)+1):
                if i == 1 and k:
                    ops.append(rng.choice((-1,0)))
                else:
                    ops.append(rng.randrange(i))
        segments.append(ops)
        if k < rank:
            can_reuse = bool(ops) and ops[-1] < len(ops)-1
            reuse = can_reuse and (mode == "twins" or bool(rng.randrange(2)))
            forks.append((rng.randint(1,8),rng.randint(2,9),rng.randint(1,9),reuse))
    return segments, forks


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(72241)
    runs = 0
    total_twins = longest = largest = 0
    for rank in (*range(13), 16, 32, 64):
        for mode in ("twins", "empty", "mixed"):
            for _ in range(32 if rank < 16 else 2):
                seg, forks = generate(rank, rng, mode)
                actual, length = chain(seg, forks)
                via_graph, cost, twins = graph(seg, forks)
                assert (actual, length) == (via_graph, cost)
                assert actual.bit_count() <= 1 << (length + 1 - actual.bit_length())
                if mode == "twins":
                    assert twins == max(0,rank-1)
                runs += 1
                total_twins += twins
                longest = max(longest,twins)
                largest = max(largest,length)
    print(f"{runs} chains, ranks 0..12,16,32,64; {total_twins} coincident joins; "
          f"max {longest} coincident joins in one chain; max length {largest}.")


if __name__ == "__main__":
    check()
