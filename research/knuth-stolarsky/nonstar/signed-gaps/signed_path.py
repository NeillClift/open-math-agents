"""KS certificate for nonconsecutive minor choices of nonzero signed grades.

Python >=3.10, stdlib. 5 denotes any weight of magnitude at least 5.
This is a companion to the unbounded estimates in the research note.
"""
from collections import Counter


def cap(n):
    return (n+1).bit_length()-1


def binade(n,s):
    return n.bit_length()-1-s


def words(counts, head):
    if not any(counts):
        yield tuple(head)
    for i,val in enumerate(counts):
        if val:
            head.append(i+1); counts[i]-=1
            yield from words(counts,head)
            head.pop(); counts[i]+=1


def mass(word,negative,available):
    # Coefficient upper and its denominator exponent; m states also track
    # largest Hamming distance allowed by the path incompatibilities.
    zero,one,den = 1,0,0
    impossible = -sum(word)-1
    mz,mo = 0,impossible
    for i,w in enumerate(word):
        if available>>i&1:
            neg=negative>>i&1
            zero,one=((zero+one)<<(w*(1-neg))),zero<<(w*neg)
            mz,mo=max(mz,mo)+w*neg,mz+w*(1-neg)
            den+=w
        else:
            zero,one=zero+one,0
            mz,mo=max(mz,mo),impossible
    return zero+one,den,max(mz,mo)


def groups(word,negative):
    big=sum(1<<i for i,g in enumerate(word) if g==5)
    mask=(1<<len(word))-1
    total=0
    chosen=big
    while True:
        if not chosen & (chosen<<1):
            available=mask & ~(big | chosen<<1 | chosen>>1)
            n,d,m=mass(word,negative,available)
            assert n % (1<<(d-m))==0
            total+=cap(n>>(d-m))
        if not chosen:
            return total
        chosen=(chosen-1)&big


def run(check=None):
    path, unit=[1,2],[1,3]
    for i in range(2,96):
        path.append(path[-1]+path[-2])
        unit.append(2*(unit[-1]+unit[-2]))
    counts=Counter()
    bysize=Counter()
    for f in range(1,96):
        c0=binade(unit[f],f)
        def ok(c,B=None):
            return c<0 or path[f] < (1<<c)+(1<<(f-c)) or (B is not None and B<=1<<(f-c))
        for b in range(f+1):
            k=f-b
            counts['pairs']+=1
            c=min(c0,binade(3**k*33**b,k+5*b))
            if ok(c,(1<<b)*cap(17**k)):
                continue
            for i in range(k+1):
                for j in range(k-i+1):
                    for h in range(k-i-j+1):
                        mult=[i,j,h,k-i-j-h,b]
                        counts['multisets']+=1
                        denom=0; B=1<<f; num=1; left=f
                        for w,u in enumerate(mult[:4],1):
                            denom+=w*u; left-=u
                            num*=((1<<w)+1)**u
                            B=min(B,(1<<left)*cap(num))
                        c=min(c0,binade(num*33**b,denom+5*b))
                        if ok(c,B):
                            continue
                        for word in words(mult,[]):
                            counts['words']+=1
                            allbits=(1<<f)-1
                            n,d,_=mass(word,0,allbits)
                            if ok(binade(n,d),B):
                                continue
                            counts['tight_words']+=1
                            def verify_signs(negative,start):
                                counts['signed_mass_tests']+=1
                                n,d,_=mass(word,negative,allbits)
                                c=binade(n,d)
                                if ok(c,B):
                                    return
                                counts['signed_group_tests']+=1
                                bysize[f]+=1
                                ub=groups(word,negative)
                                if check is not None:
                                    check(word,negative,n,d,ub)
                                if not ok(c,ub):
                                    print('UNRESOLVED',word,negative,c,ub, dict(counts),flush=True)
                                    raise AssertionError
                                for ix in range(start,f):
                                    verify_signs(negative|(1<<ix),ix+1)
                            verify_signs(0,0)
    print('Signed path certificate',dict(counts),dict(bysize))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run()
