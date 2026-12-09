"""Exact controls on two parent-labelled additions around the last hole."""
from collections import Counter


def check(prefix, u_index, w_index, doublings, suffix_length, counts, examples):
    u, w = prefix[u_index], prefix[w_index]
    assert u == prefix[-1] and w < u
    ops = []
    vals = list(prefix)

    def append(i, j):
        ops.append((i, j))
        vals.append(vals[i] + vals[j])

    append(u_index, w_index)
    for _ in range(doublings):
        append(len(vals)-1, len(vals)-1)
    p = len(vals)-1
    P = vals[p]
    assert P > 3*u
    append(p, u_index)
    b = p+1
    append(p, p)
    t = p+2
    fg = [(0, 0)]*b + [(0, 1), (1, 0)]

    def visit(left, uses):
        if not left:
            if uses != 2:
                return
            n = vals[-1]
            F, G = fg[-1]
            e, D = P*(2*F+G), u*G
            k = n.bit_length()-1
            assert n == e+D and 0<G<=2*F
            counts["two uses"] += 1
            if e >= 1 << k:
                counts["same binade"] += 1
            else:
                assert e >= 1 << (k-1)
                assert n*(2*P) < (1 << k)*(2*P+u)
                assert n.bit_count() <= e.bit_count()+D.bit_count()-(k-D.bit_length()+1)
                if D.bit_count() <= k-D.bit_length()+1:
                    counts["carry test"] += 1
                else:
                    counts["both tests missed"] += 1
                    if u==47 and w==42 and not examples:
                        examples.append((tuple(vals), tuple(ops), F, G, e, D))
            return
        major = len(vals)-1
        for minor in [b, *range(t, major+1)]:
            nxt = uses + int(minor == b)
            if nxt>2 or nxt+left-1<2:
                continue
            append(major, minor)
            fg.append(tuple(x+y for x,y in zip(fg[major],fg[minor])))
            visit(left-1, nxt)
            fg.pop()
            vals.pop()
            ops.pop()

    visit(suffix_length, 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = Counter()
    examples = []
    # 8=4+4 is the first hole. Each indicated prefix is an actual chain.
    for prefix in ([1,2,4,5,8,16,21,42,47], [1,2,4,5,8,16,21,42]):
        for j in range(len(prefix)-1):
            for d in (2,3):
                for length in range(2,7):
                    check(prefix,len(prefix)-1,j,d,length,counts,examples)
    print(dict(counts))
    print("Coupled example missed by both tests:", examples)
