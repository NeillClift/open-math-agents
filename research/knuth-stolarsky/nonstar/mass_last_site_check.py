"""Replay physical prefix/suffix caps at the last of two nonstar steps."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import sys

from mass_certificate import live_chains


def logarithm(x):
    x=Fraction(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    return k-int(x < Fraction(2)**k)


def check_boundary_split():
    """Check a live prefix and two-use suffix, including binade crossings."""
    # 4=3+1, 5=4+1, 8=4+4, 13=8+5 keep the labelled first hole live.
    prefix=[1,2,3,4,5,8,13,26,52,104]
    i=len(prefix)-1
    w=prefix[i]
    checks=0
    for d in range(1,5):
        for sides in combinations_with_replacement(range(i),d):
            u=w+sum(prefix[j] for j in sides)
            if u>=2*w:
                continue
            for e in range(1,4):
                P=(u+w)<<e
                if P<=3*u:
                    continue
                for gap1 in range(3):
                    for gap2 in range(3):
                        # (2P) -> doubles -> +b -> doubles -> +b.
                        def suffix(p,b):
                            return (((2*p<<gap1)+b)<<gap2)+b
                        F=suffix(1<<e,(1<<e)+1)
                        G=suffix(1<<e,1<<e)
                        assert F+G==suffix(1<<(e+1),(1<<(e+1))+1)
                        n=suffix(P,P+u)
                        assert n==u*F+w*G==w*(F+G)+sum(prefix[j]*F for j in sides)
                        T=e+4+gap1+gap2  # e doubles, b, 2P, +b, +b
                        L=i+d+1+T
                        budget=Fraction(2)**(L-logarithm(n))
                        cap0=Fraction(2)**(i+T+1-logarithm(w*(F+G)))
                        assert (w*(F+G)).bit_count()<=cap0<=budget*Fraction(2)**(1-d)
                        caps=[]
                        for j in sides:
                            cap=Fraction(2)**(j+T-logarithm(prefix[j]*F))
                            assert (prefix[j]*F).bit_count()<=cap<=budget*Fraction(2)**(1-d)
                            caps.append(cap)
                        if d>=3:
                            assert cap0+sum(caps)<=budget
                        if d==2 and sides[0]==sides[1]:
                            assert cap0+caps[0]<=budget
                        checks+=1
    return checks


def inspect(ops):
    holes=[i for i,pair in enumerate(ops[1:],1) if i-1 not in pair]
    if len(holes)!=2:
        return
    first,t=holes
    vals=[1]
    for j,l in ops[1:]:
        vals.append(vals[j]+vals[l])
        assert vals[-1]>vals[-2]
    w=[0]*(t+1)
    X,R=[],[]
    for i in range(t,len(ops)):
        if i>t:
            w.append(w[-1]+(ops[i]==(i-1,i-1)))
        for j in ops[i]:
            if j<t:
                X.append((j,i))
            elif j<i-1:
                R.append((j,i))
    k=len(X)
    p=max(ops[t])
    m=t-1-p
    b=vals[t-1]
    base_slots=t-1+len(R)
    D=w[-1]

    def start(j,i,extra=None):
        # Track ancestry multiplicities for two injected parent values.
        coeff={i:(1,0)}
        total=0
        seen=0
        for l in range(i+1,len(ops)):
            a,d=coeff[l-1]
            new=(a,d)
            if ops[l]==(l-1,l-1):
                new=(2*a,2*d)
                total+=1
            elif extra and l==extra[1]:
                new=(a,d+1)
            else:
                minor=next(z for z in ops[l] if z!=l-1)
                if minor>=i:
                    e,f=coeff[minor]
                    new=(a+e,d+f)
                    seen+=1
            coeff[l]=new
        a,d=coeff[len(ops)-1]
        assert total==D-w[i]
        return a*vals[j]+(d*vals[extra[0]] if extra else 0),seen

    C=Fraction(start(t-1,t)[0], b*2**D)
    A=b*C
    K=Fraction(2)**logarithm(A)
    U=Fraction(2)**(base_slots-logarithm(A))
    B=Fraction(vals[-1],2**D)
    budget=(Fraction(2)**(len(ops)-1-logarithm(vals[-1])))
    assert budget==Fraction(2)**(base_slots+k-1-logarithm(B))
    records=[]
    for j,i in X:
        n,retained=start(j,i)
        q=Fraction(n,2**(D-w[i]))
        cap=Fraction(2)**(j+retained-logarithm(q))
        deletion=base_slots-j-retained
        assert q*2**deletion>=A and q<=A
        assert cap<=U and n.bit_count()<=cap
        records.append((j,i,Fraction(n,2**D),cap,deletion))
    assert B==sum(r[2] for r in records)
    pair_input=vals[t]*C
    cap_m=Fraction(2)**(base_slots+1-m-logarithm(pair_input))
    assert pair_input==sum(r[2] for r in records[:2]) and cap_m<=U
    later=records[2:]
    for (j,i,y,cost,loss),(jj,ii,yy,_,_) in combinations(later,2):
        if jj>j:
            continue
        value,retained=start(j,i,extra=(jj,ii))
        assert Fraction(value,2**D)==y+yy
        cap=Fraction(2)**(j+retained+1-logarithm((y+yy)*2**w[i]))
        assert value.bit_count()<=cap and base_slots-loss==j+retained
    both=any(j<first for j,i in X)
    if cap_m+sum(r[3] for r in later)<=budget:
        return k,both,"caps"
    if any(j==t-1 and d==0 and w[i]==0 for j,i,_,_,d in later):
        return k,both,"default"
    if k>=7:
        raise AssertionError("Seven-crossing bound should have settled chain")
    if k==3:
        assert sum(j==t-1 for j,*_ in later)==1
        return k,both,"exchange"
    if k==6:
        if any((j,i)!=(jj,ii) and l==ll==0 and w[i]==w[ii]
               for (j,i,_,_,l),(jj,ii,_,_,ll) in combinations(later,2)):
            return k,both,"full duplicate"
        assert pair_input>=2*K
        assert all(r[3]==U for r in later)
        assert all(r[0]==t-1 or r[0]<p for r in later)
        top=[r for r in later if r[0]==t-1]
        assert top and top[0][-1]==0
        if len(top)==1:
            return k,both,"exchange"
        assert any((top[0][2]+r[2])*2**w[top[0][1]]>=2*K for r in top[1:])
        return k,both,"six paired"
    if k==5:
        assert B>=8*K
        if any(j>=jj for (j,*_),(jj,*__) in combinations(later,2)):
            return k,both,"five paired"
        assert sum(j==t-1 for j,*_ in later)==1
        return k,both,"exchange"
    assert k==4
    if any(j!=t-1 for j,i,y,c,d in later):
        return k,both,"exchange"
    j,i,y,_,d=later[0]
    both_top=sum(r[2] for r in later)
    if cap_m+Fraction(2)**(base_slots-d+1-logarithm(both_top*2**w[i]))<=budget:
        return k,both,"four paired"
    assert pair_input>3*K and 3*K/2<vals[p]*C<2*K
    if m>=2:
        return k,both,"long bypass"
    j1,j2=sorted(ops[t-1])
    if j2<p and j1==j2:
        return k,both,"equal older parents"
    if Fraction(2)**(j1+len(R)-logarithm(vals[j1]*C))<=U/4:
        return k,both,"smaller operand"
    assert j2==p
    assert vals[p]>3*vals[j1]
    assert all(ops[i]==(i-1,i-1) for i in range(j1+2,p+1))
    assert ops[t]==(p,p) and not both
    return k,both,"residual separate"


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(check_boundary_split(),"two-site boundary decompositions")
    depth=int(sys.argv[1]) if len(sys.argv)>1 else 7
    example=((), (0,0), (0,1), (0,2), (0,3), (3,4), (5,3), (4,5),
             (6,6), (8,8), (9,7), (10,10), (11,11), (12,12), (13,7))
    assert inspect(example)==(4,True,"smaller operand")
    counts=Counter()
    total=0
    for length in range(1,depth+1):
        for ops in live_chains(length):
            total+=1
            case=inspect(ops)
            if case:
                counts[case]+=1
    print(total,"live chains;",sum(counts.values()),"two-site;",
          sum(v for (_,both,_),v in counts.items() if both),"with shared jump")
    print(dict(sorted(counts.items())))
