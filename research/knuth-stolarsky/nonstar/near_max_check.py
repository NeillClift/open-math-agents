"""Arithmetic controls for near-max-growth.md. Run with Python 3.10 or later."""
from collections import Counter
from itertools import combinations_with_replacement, product


def check_prefixes():
    counts = Counter()
    for old in ([1, 2, 3, 5, 8], [1, 2, 4, 5, 8, 9, 10],
                [1, 2, 4, 8, 9, 10, 11, 12, 16], [1, 2, 4, 5, 8, 13, 18, 21, 26]):
        t = old[-1]
        j = len(old)-1
        values = list(old)
        reaches = [False]*j + [True]
        parents = []

        def visit():
            delta = len(parents)
            if delta and reaches[-1] and 2*values[-1]+t > (3*t << (delta-1)):
                w = values[-1]
                exceptions = [d for d in range(2, delta+1) if values[j+d] != 2*values[j+d-1]]
                assert len(exceptions) <= 1
                p = values[j+1]
                if not exceptions:
                    assert w == p << (delta-1) and j in parents[0]
                    counts['no later exception'] += 1
                else:
                    k, = exceptions
                    assert 0 <= (3*t << (delta-2)) - w < (t+1)//2
                    if k == 2:
                        left, right = parents[1]
                        assert right == j+1 and left <= j
                        b = values[left]
                        assert ((2*t-p + t-b) << (delta-1)) < t
                        assert j in parents[0] or left == j
                        counts['second gate exceptional'] += 1
                    else:
                        assert w == (3*p << (delta-3)) and j in parents[0]
                        assert ((3*(2*t-p)) << (delta-2)) < t
                        counts['later exceptional gate'] += 1
            if delta == 7:
                return
            # Even at maximal future growth a missed weak threshold cannot recover.
            if delta and 2*values[-1]+t <= (3*t << (delta-1)):
                return
            for a,b in combinations_with_replacement(range(len(values)), 2):
                x = values[a]+values[b]
                if x <= values[-1]:
                    continue
                parents.append((a,b)); values.append(x); reaches.append(reaches[a] or reaches[b])
                visit()
                reaches.pop(); values.pop(); parents.pop()

        visit()
    assert all(counts.values()) and len(counts) == 3
    return counts


def check_binades():
    counts = Counter()
    for w in range(2, 61):
        for t in range(1, w):
            mind = 1
            while (t << mind) < w:
                mind += 1
            for delta,e,h,m in product(range(mind,mind+3), range(1,4),range(1,5),range(1,5)):
                for F,Q in [(1,1),(1,2),(2,3),(4,5)]:
                    U,u = 2*w+t,w+t
                    P = U << e
                    S = P+u
                    r = Q << (h+m)
                    s = (Q << m) + F
                    n = 2*P*r+S*s
                    K = 1 << ((S*Q).bit_length()-1)
                    if 2*P*Q <= 3*K or n < (4*K << (h+m)):
                        continue
                    W = K >> e
                    assert W.bit_length() == (U*Q).bit_length()
                    assert n.bit_length() == W.bit_length()+e+h+m+2
                    if u*Q >= W or (t*Q << delta) >= W:
                        continue
                    assert 2*w+t > (3*t << (delta-1))
                    assert (1 << (h+m))*Q < ((1 << delta)+1)*((Q << m)+F)
                    assert h <= delta or (h==2 and delta==m==1 and 3*F>2*Q)
                    counts[('h relation',h>delta)] += 1
    return counts


def check_star_rewrites():
    counts = Counter()
    for u,P,h in product((1,3,13,82), (4,11,135,316,962), range(1,9)):
        if P <= 3*u:
            continue
        for returns in (False, True):
            for diagonal in (1,2):
                m = h + diagonal - int(returns)
                S = P+u
                Z = P << (h+1)
                T = Z+S
                X = T << m
                V = X+S
                Y = V+X
                seq = [u,P]

                def add(operand):
                    assert operand in seq
                    seq.append(seq[-1]+operand)
                    return seq[-1]

                for _ in range(h+1):
                    add(seq[-1])
                E = add(u)
                if diagonal == 1:
                    for _ in range(m+int(returns)):
                        add(seq[-1])
                    add(E)
                    add(P)
                else:
                    assert add(P)==T
                    add(E)
                    for _ in range(h+1):
                        add(seq[-1])
                    add(T)
                old = Y if returns else V
                assert seq[-1] == old and len(seq)-2 == h+m+4+int(returns)
                # Use both the preserved boundary and newer gates further on.
                right = [old]
                cut = len(seq)-1
                for idx in (0,0,1,1,0):
                    right.append(right[-1] + right[idx])
                    assert add(seq[cut+idx]) == right[-1]
                counts[('return' if returns else 'no return',diagonal)] += 1
    return counts


def check_two_output_obstruction():
    V = (173,91)
    Y = (341,179)
    # Basis (w,t). The current value is w. Both named inputs are available.
    values = [(0,1),(1,0)]
    states = 0

    def visit(left, saw_v):
        nonlocal states
        states += 1
        x,y = values[-1]
        if (x,y) == Y:
            return saw_v
        if not left or x << left < Y[0] or max(1,y) << left < Y[1]:
            return False
        if not saw_v and (x>V[0] or y>V[1]):
            return False
        for index in reversed(range(len(values))):
            a,b=values[index]
            child=(x+a,y+b)
            if child[0]>Y[0] or child[1]>Y[1]:
                continue
            values.append(child)
            found=visit(left-1,saw_v or child==V)
            values.pop()
            if found:
                return True
        return False

    assert not visit(12,False)
    return states


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    print(check_prefixes())
    print(check_binades())
    print(check_star_rewrites())
    print("Two-coordinate search states:",check_two_output_obstruction())
