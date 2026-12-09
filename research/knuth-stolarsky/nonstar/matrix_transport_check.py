"""Check the two-pair transport examples using only integer and rational arithmetic."""
from fractions import Fraction
from itertools import product
from math import gcd


def binade(n):
    assert n > 0
    return n.bit_length() - 1


def ceiling_log(n):
    return (n-1).bit_length()


def verify(values):
    assert values[0] == 1
    for index, value in enumerate(values[1:], 1):
        previous = values[:index]
        assert value > previous[-1]
        assert any(value - operand in previous for operand in previous)


def extend(values, t, e, h, m, returned, later):
    """Replay the physical suffix, keeping its old operands and return explicit."""
    values = list(values)
    w = values[-1]
    assert t in values[:-1] and min(e, h, m) >= 1
    def add(x, y):
        assert x in values and y in values and x+y > values[-1]
        values.append(x+y)
        return x+y
    u = add(w, t)
    U = add(u, w)
    P = U
    for _ in range(e):
        P = add(P, P)
    S = add(P, u)
    z = add(P, P)
    for _ in range(h):
        z = add(z, z)
    X = add(z, S)
    for _ in range(m):
        X = add(X, X)
    V = add(X, S)
    history = [V]
    if returned:
        history.append(add(V, X))
    for idx in later:
        history.append(add(history[-1], history[idx]))
    return values


def multiply(values, factor_chain):
    result = list(values)
    n = result[-1]
    for index in range(1, len(factor_chain)):
        increment = factor_chain[index] - factor_chain[index-1]
        assert increment in factor_chain[:index]
        assert n*increment in result
        result.append(result[-1]+n*increment)
    return result


def added_prefix(prefix):
    x = prefix[-1]
    return prefix + [x+1, 2*x, 3*x+1, 5*x+1, 10*x+2,
                     20*x+4, 40*x+8, 40*x+9, 80*x+17]


def check_family(prefix):
    a = len(prefix)-1
    x = prefix[-1]
    full = added_prefix(prefix)
    verify(full)
    t, w = full[-2:]
    assert w == 2*t-1 and gcd(w,t) == 1
    scale = multiply(prefix, [1,2,4,5,10,20,40])
    assert len(scale)-1 == a+6
    rows = 0
    for e,h,m in product(range(1,4),range(1,5),range(1,5)):
        for returned,later in ((False,()), (False,(0,0)), (True,()),
                               (True,(0,1,3,3))):
            args = (e,h,m,returned,later)
            physical = extend(full,t,*args)
            first = multiply(extend([1,2],1,*args), scale)
            second = extend([1,2,4,8,9,17],9,*args)
            n,z,y = physical[-1],first[-1],second[-1]
            L = len(physical)-1
            assert z+y == n and n < 2*z and n < (y<<(a+3))
            assert len(first)-1 == L-2 and len(second)-1 == L-a-4
            for chain in (first,second):
                k = len(chain)-1-binade(chain[-1])
                assert chain[-1].bit_count() <= 1<<k <= 1<<(L-binade(n)-1)
            rows += 1
    return rows


def comparison(f):
    x = 1<<f
    t,w = 40*x+9,80*x+17
    i = f+9
    u,U = w+t,2*w+t
    b = ceiling_log(22*U+3*u)-4
    quota = 1<<(i+5-b)
    assert (3*U.bit_count()+2*u.bit_count(),quota)==(35,32)
    assert ((5*U).bit_count()+U.bit_count()+2*u.bit_count(),quota)==(33,32)
    # Upper mantissa bin of prefix-census.md, where the old bound misses.
    K0 = 1<<(f+8)
    lo = Fraction(3*K0,2*U)
    hi = min(2,Fraction(K0,u),Fraction(K0,2*t))
    assert 1<lo<hi
    def cap(v,length):
        return min(v.bit_count(), 1<<(length-binade((v*lo).__floor__())))
    pair = cap(w,i)+cap(t,i-1)
    cu,cU = min(pair,cap(u,i+1)),min(pair,cap(U,i+2))
    cHU = min(2*cU,cap(5*U,i+5))
    assert (cHU+cU+2*cu,(16<<i)//K0)==(33,32)


def common_factor_example():
    seed = [1,2,4,5,8,13,26,52,104,208,213,421,842]
    verify(seed)
    args = 1,1,1,False,()
    small = extend(seed,213,*args)
    normalized_then_scaled = multiply(small,[1,2,3])
    scaled_first = [1,2]+[3*v for v in seed]
    old = extend(scaled_first,3*213,*args)
    assert len(normalized_then_scaled) == len(old)
    assert small[-1] == 44899 and old[-1] == normalized_then_scaled[-1] == 134697
    assert binade(old[-1]) == binade(small[-1])+binade(3)+1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    bases = [[1,2,3,6,7], [1,2,3,5,8,13], [1,2,4,8,16,32,64,128,256]]
    total = sum(check_family(base) for base in bases)
    for f in range(8,129):
        comparison(f)
    common_factor_example()
    print(f"Verified {total} labelled suffixes, 121 binade comparisons and the common-factor replay.")
