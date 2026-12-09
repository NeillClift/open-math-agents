"""Directly project the entire suffix onto each individual earlier operand."""
from itertools import product
from ancestral_projection import FIRST, SECOND, THIRD, LATE_HOLE, cap, label_prefix

def whole(prefix,j,e,h,m,echo,tail):
    i=len(prefix)
    labels=prefix+[(i,j),(i+1,i)]
    def plus(k):
        labels.append((len(labels),k));return len(labels)
    def twice():return plus(len(labels))
    for _ in range(e):p=twice()
    saved=plus(i+1)
    labels.append((p,p))
    for _ in range(h):twice()
    plus(saved)
    for _ in range(m):x=twice()
    v=plus(saved)
    if echo:plus(x)
    for k in tail:plus(v+k)
    values=label_prefix(labels)
    first=next(k for k,(p,q) in enumerate(labels,1) if k-1 not in (p,q))
    candidates=[]
    for k in range(first-1,i+1):
        terms=[]
        for z in range(k+1):
            row=[int(v0==z) for v0 in range(k+1)]
            constructed=[1]
            projected_holes=0
            for p,q in labels[k:]:
                a,b=row[p],row[q]
                x=a+b
                row.append(x)
                if x in (0,constructed[-1]):
                    continue
                assert x>constructed[-1] and a in constructed and b in constructed
                projected_holes+=constructed[-1] not in (a,b)
                constructed.append(x)
            coeff=row[-1]
            if coeff:
                assert coeff==constructed[-1] and projected_holes<=1
                product=values[z]*coeff
                cost=cap(product,z+len(constructed)-1)
                assert product.bit_count()<=cost
                terms.append((cost,z,coeff))
        assert sum(values[z]*coef for c,z,coef in terms)==values[-1]
        candidates.append((sum(c for c,z,coef in terms),k,terms))
    return min(candidates),cap(values[-1],len(labels))

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    fixtures = [
        ((THIRD,13,2,1,3,True,(1,1,0,3,3)),192,256),
        ((LATE_HOLE,20,5,1,1,True,(1,0,2,4,4)),320,256),
        ((FIRST,6,3,2,5,False,()),80,64),
        ((SECOND,10,4,1,4,True,(0,1,3,3)),96,128),
    ]
    for args,expected,limit in fixtures:
        result,budget=whole(*args)
        assert result[0]==expected and budget==limit
        print(result,budget)
    checks=0
    for (prefix,j,*_),e,h,m,(echo,tail) in product(
        (x[0] for x in fixtures), (1,3), (1,2,4), (1,2,3),
        ((False,()),(True,()),(True,(0,1,3,3)))):
        whole(prefix,j,e,h,m,echo,tail)
        checks+=1
    print("Checked labelled suffixes:",checks)
