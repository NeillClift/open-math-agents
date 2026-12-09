"""Exact arithmetic checks for three and four Fibonacci updates.

Keep suffix_layers.py alongside this file. Run with assertions enabled.
"""
from itertools import product

from suffix_layers import endpoint_circuit, propagate


def binade(x):
    return x.bit_length()-1


def verify_arithmetic(x,y,k,e,m,F,Q):
    assert 0<y<x and F<=Q<=2*F and k in (3,4)
    # The model follows the actual two-component updates.
    w,t=x,y
    for _ in range(k):
        w,t=w+t,w
    U,u=2*w+t,w+t
    if k==3:
        assert (U,u)==(8*x+5*y,5*x+3*y)
    else:
        assert (U,u)==(13*x+8*y,8*x+5*y)
    P=U<<e
    S=P+u
    # The receiving gate after h=1 is 4P+S.
    X=(4*P+S)<<m
    n=Q*X+F*S
    assert n==(5*U*Q<<(e+m))+(U*F<<e)+(u*Q<<m)+u*F
    D=e+m+3
    T=1<<binade(x*Q)
    K=1<<(binade(n)-D)
    assert (32*K)<=(22*U+3*u)*Q
    if k==4:
        assert K<=16*T
    elif K>8*T:
        assert K==16*T and y*Q>T and 5*x*Q>8*T
    return n,K,T


def main():
    # Arbitrary F,Q satisfying the ratio constraint stress the size proof.
    low,high=0,0
    for x in range(2,80):
        for y in range(1,x):
            for k,e,m,(F,Q) in product((3,4),(1,3),(1,4),((1,1),(2,3),(7,13))):
                _,K,T=verify_arithmetic(x,y,k,e,m,F,Q)
                if k==3 and K==16*T:
                    high+=1
                else:
                    low+=1
    assert high and low
    cases=0
    # One prefix has a nonstar step, the others are star.
    for prefix,yidx in (([(0,0),(1,1),(2,0),(2,2)],3),
                        ([(0,0),(1,0),(2,1),(3,2)],1),
                        ([(0,0),(1,0),(2,1),(3,2)],3)):
        vals=propagate([None]+prefix,[1])
        for k,e,m,echo in product((3,4),(1,3),(1,4),(False,True)):
            gates=prefix[:]
            hi,lo=len(prefix),yidx
            for _ in range(k):
                gates.append((hi,lo))
                hi,lo=hi+1,hi
            tail=(0,1,1) if echo else (0,0)
            parents=endpoint_circuit(gates,lo,e,1,m,echo,tail)
            # Obtain the true terminal coefficients by repropagating with
            # (X,V)=(0,1) and (1,1).
            at_V=len(parents)-1-len(tail)-int(echo)
            seed=[0]*at_V+[1]
            F=propagate(parents,seed[:])[-1]
            seed[at_V-1]=1
            Q=propagate(parents,seed)[-1]
            n,_,_=verify_arithmetic(vals[-1],vals[yidx],k,e,m,F,Q)
            assert n==propagate(parents,[1])[-1]
            cases+=1
    print("Scalar tests (all other rows, three-update high binade):",low,high)
    print("Verified labelled update and suffix circuits:",cases)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    main()
