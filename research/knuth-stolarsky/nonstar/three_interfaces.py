"""Compare three physical doubling forks against one prerequisite graph.

Python 3.10+. The physical side uses only labelled ordinary additions.
The graph side enumerates weighted subsets by vertex deletion and linking.
"""
from collections import Counter
from functools import cache
from itertools import product


def physical(segments, left_flags, weights):
    gates = []
    values = [1]

    def add(i,j):
        gates.append((i,j))
        value = values[i]+values[j]
        assert value > values[-1]
        values.append(value)
        return len(gates)

    def double(i,n):
        for _ in range(n):
            i = add(i,i)
        return i

    x = v = 0
    for index, segment in enumerate(segments):
        at = {-1:x,0:v}
        for k, op in enumerate(segment,1):
            j = k-1 if op == 'D' else op
            assert j == k-1 if op=='D' else (-1 <= j < k-1 and (j != -1 or k == 1))
            at[k] = add(at[k-1],at[j])
        U = at[len(segment)]
        if index == 3:
            break
        u = at[len(segment)-1] if left_flags[index] else U
        if left_flags[index]:
            assert segment and segment[-1] != 'D'
        e,q,d = weights[index]
        p = double(U,e)
        s = add(p,u)
        t = add(double(p,q),s)
        x = double(t,d)
        v = add(x,s)
    used = {len(gates)}
    for k in range(len(gates),0,-1):
        if k in used:
            used.update(gates[k-1])
    assert len(used) == len(values)
    assert sum(k-1 not in pair for k,pair in enumerate(gates,1)) == 3
    return values[-1],len(gates)


def graph(segments, left_flags, weights):
    # Roots first so exclusion disables their children before either can be
    # chosen; an included root permits both children subject to conflicts.
    raw = [q for e,q,d in weights]
    for e,q,d in weights:
        raw.extend((e,d))
    conflicts = [0]*len(raw)
    children = [0]*len(raw)
    for i in range(3):
        children[i] = 3 << (3+2*i)
    E = sum(raw) + sum(segment.count('D') for segment in segments)

    def link(i,j):
        conflicts[i] |= 1<<j
        conflicts[j] |= 1<<i

    twins = 0
    for g,segment in enumerate(segments):
        local = []
        doubles = [k for k,op in enumerate(segment,1) if op=='D']
        for end,op in enumerate(segment,1):
            if op == 'D':
                continue
            start = op
            vert = len(raw)
            raw.append(sum(start < k <= end for k in doubles))
            conflicts.append(0)
            children.append(0)
            for lo,hi,other in local:
                if max(start,lo) < min(end,hi):
                    link(vert,other)
            local.append((start,end,vert))
            # The same ordinary vertex may have both of these neighbors.
            near_left = g>0 and start==-1 and end==1
            near_right = g<3 and left_flags[g] and end==len(segment)
            if near_left:
                link(vert,3+2*(g-1)+1)
            if near_right:
                link(vert,3+2*g)
            twins += int(near_left and near_right)

    @cache
    def mass(available):
        if not available:
            return 1 << E
        first = available & -available
        v = first.bit_length()-1
        rest = available ^ first
        excluded = mass(rest & ~children[v])
        included = mass(rest & ~conflicts[v])
        # Recursive intermediate masks can allow more ordinary intervals
        # than in a specific path, but their total raw weight on a path
        # plus this vertex's weight is bounded by E.
        assert included % (1 << raw[v]) == 0
        return excluded + (included >> raw[v])

    return mass((1<<len(raw))-1), E+len(raw), twins


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    prefix = [(('D',),False), (('D',0,1),True)]
    # (segment, whether the next fork reuses its penultimate input).
    middle = [((),False), (('D',),False), ((-1,),False), ((-1,),True),
              ((-1,0),True), ((-1,'D',0,2),True), (('D',0,1),True)]
    terminal = [(),('D',),(-1,),(-1,0),('D',0,1)]
    weight_sets = [((1,2,1),(2,3,1),(1,2,2)),
                   ((3,3,1),(1,2,4),(4,2,1)),
                   ((2,2,3),(3,4,1),(1,3,3))]
    tally = Counter()
    witness = None
    for p,mid1,mid2,end,weights in product(prefix,middle,middle,terminal,weight_sets):
        segments = (p[0],mid1[0],mid2[0],end)
        left_flags = (p[1],mid1[1],mid2[1])
        n,L = physical(segments,left_flags,weights)
        m,c,twins = graph(segments,left_flags,weights)
        assert (m,c) == (n,L)
        assert n.bit_count() <= (1 << (L+1-n.bit_length()))
        tally[twins] += 1
        if twins == 2 and witness is None:
            witness = (segments,left_flags,weights,n,L)
    assert set(tally) == {0,1,2}
    print('Three-fork circuits by number of doubly marked middle intervals:',
          dict(sorted(tally.items())))
    print('Both interfaces coincident:',witness)


if __name__ == '__main__':
    main()
