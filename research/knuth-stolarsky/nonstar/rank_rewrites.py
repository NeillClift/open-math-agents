"""Exact parent-labelled tests of the two hole-count-preserving rewrites.

Run with Python 3.10+ and assertions enabled. Each named gate keeps its label
across the rewrite if it retains its old output. The first gate named 1 is the
initial value, not an addition. No test assumes the example passed the earlier
numeric caps; the point here is to exercise the rewrite and its suffix.
"""
from collections import Counter
from itertools import product


def values(gates):
    val = {}
    for index, (name, a, b) in enumerate(gates):
        assert name not in val
        if index == 0:
            assert (name, a, b) == ("1", None, None)
            val[name] = 1
        else:
            val[name] = val[a] + val[b]
            assert val[name] > val[gates[index - 1][0]]
    live = {gates[-1][0]}
    for name, a, b in reversed(gates[1:]):
        assert name in live, ("dead gate", name)
        live.update((a, b))
    return val


def add(gates, name, minor, major=None):
    gates.append((name, gates[-1][0] if major is None else major, minor))
    return name


def holes(gates):
    return {name for (prev, _, _), (name, a, b) in zip(gates, gates[1:])
            if prev not in (a, b)}


def crossings(gates, hole="r"):
    where = [name for name, _, _ in gates].index(hole)
    before = {name for name, _, _ in gates[:where]}
    return [(name, a) for name, major, minor in gates[where:]
            for a in (major, minor) if a in before]


def powers(gates, stem, count, arg=None):
    for i in range(1, count+1):
        src = gates[-1][0] if arg is None or i != 1 else arg
        add(gates, f"{stem}.{i}", src, src)
    return gates[-1][0]


def prefix(copies):
    gates = [("1", None, None)]
    for i in range(copies):
        # Multiplication by 7 via a one-hole live circuit.
        u = gates[-1][0]
        a = add(gates, f"p{i}.two", u)
        c = add(gates, f"p{i}.three", u)
        add(gates, f"p{i}.four", a, a)
        add(gates, f"p{i}.seven", c)
    return gates


def protected(gates, u, w, count, style, phase):
    """Suffix that only reads u and w outside itself; w=None means pure."""
    start = len(gates)
    for i in range(count):
        g = f"F{i}"
        if w is not None:
            add(gates, g+".U", w, u)
        p = powers(gates, g+".P", 2+(i+phase)%2)
        s = add(gates, g+".S", u)
        powers(gates, g+".Z", 2+(i+phase)%3, p)
        add(gates, g+".T", s)
        x = powers(gates, g+".X", 1+(i+phase)%2)
        v = add(gates, g+".V", s)
        if i+1 == count:
            break
        join = ("empty", "shared", "separate")[(i+phase)%3] if style == "mixed" else style
        if join == "empty":
            u, w = v, None
        elif join == "shared":
            u, w = v, x  # The first return and optional last minor coincide.
        else:
            w = add(gates, g+".return", x)
            u = add(gates, g+".later", v)
    return gates[start:]


def split(gates, z, inject, first_minor):
    """Delete z, and add both its original inputs separately at inject."""
    parents = {n:(a,b) for n,a,b in gates}
    a,b = parents[z]
    other = b if first_minor == a else a
    assert first_minor in (a,b)
    label = inject + ".split-" + z
    pos = next(i for i,g in enumerate(gates) if g[0]==inject)
    pred = gates[pos-1][0]
    assert sorted((pred,z))==sorted(parents[inject])
    assert sum(int(x==z)+int(y==z) for _,x,y in gates)==1
    result = []
    for g in gates:
        if g[0] == inject:
            result.extend(((label,pred,first_minor),(inject,label,other)))
        elif g[0] != z:
            result.append(g)
    return result


def compare(before, after, removed, locked, expected_count=None):
    old, new = values(before), values(after)
    assert len(old)==len(new)
    assert holes(before)==holes(after)
    assert set(old)-set(new)=={removed}
    assert all(new[label]==v for label,v in old.items() if label!=removed)
    assert after[-len(locked):]==locked==before[-len(locked):]
    if expected_count is not None:
        assert len(crossings(after))==expected_count
    return after


def unique_case(two_splits, touch, copies, count, style, phase):
    g = prefix(copies)
    unit = g[-1][0]
    two = add(g,"two",unit)
    four = add(g,"four",two)
    if two_splits:
        p = add(g,"eight",four)
        add(g,"z1",unit)
        add(g,"z2",unit)
        add(g,"z3",two)
        add(g,"r",p,p)
        k = add(g,"owner",unit)
        add(g,"use","z3")
        rewrites = [("z3",two),("z2",unit)]
    else:
        add(g,"z1",unit)
        add(g,"z2",unit)
        add(g,"r",four,four)
        add(g,"nine",unit)
        k = add(g,"owner","z1")
        add(g,"use","z2")
        rewrites = [("z2","z1")]
    if touch == "u":
        u, w = "use", k
    elif touch == "w":
        w = "use"
        u = add(g,"u","r")
    else:
        w = add(g,"w","r")
        u = add(g,"u","r")
    locked = protected(g,u,w,count,style,phase)
    n0 = len(crossings(g))
    assert n0 == (4 if two_splits else 5)
    for step,(z,first) in enumerate(rewrites,1):
        g=compare(g,split(g,z,"use",first),z,locked,n0+step)
    return values(g)[g[-1][0]]


def absorb_case(touch, copies, count, style, phase):
    g=prefix(copies)
    v=g[-1][0]
    p=powers(g,"p",3)
    s=add(g,"s",v)
    add(g,"r",p,p)
    z=powers(g,"Z",1+phase%2)
    add(g,"old-T",s)
    add(g,"W",z)
    x=powers(g,"Xd",1+phase%3)
    end=add(g,"V",s)
    u,w=end,None
    if touch=="shared":
        w=x
    elif touch=="before":
        w=add(g,"return",x)
        u=add(g,"u",end)
    locked=protected(g,u,w,count,style,phase)
    result=[]
    for gate in g:
        if gate[0]=="old-T":
            result.append(("new-2Z",z,z))
        elif gate[0]=="W":
            result.append(("W","new-2Z",s))
        else:
            result.append(gate)
    assert crossings(g)[-2:]==[("old-T",s),(end,s)]
    compare(g,result,"old-T",locked,4)
    assert crossings(result)[-2:]==[("W",s),(end,s)]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tally=Counter()
    for copies,count,style,phase in product((0,1,3),(1,2,3,4,7,12),
                          ("empty","shared","separate","mixed"),range(3)):
        for touch,two_splits in product(("u","w","before"),(False,True)):
            unique_case(two_splits,touch,copies,count,style,phase)
            tally[("4->5->6" if two_splits else "5->6",touch)] += 1
        for touch in ("empty","shared","before"):
            absorb_case(touch,copies,count,style,phase)
            tally["absorb",touch]+=1
    assert sum(tally.values())==1944
    print("Labelled programs:",sum(tally.values()),"through 12 protected forks")
    for key,val in sorted(tally.items()):
        print(*key,val)
    assert unique_case(False,"u",0,1,"empty",0)==1556
    # Display the smaller witness with just one left doubling in its guard.
    old=[("1",None,None)]
    for label,minor in (("2","1"),("4","2"),("5","1"),("6","1")):
        add(old,label,minor)
    add(old,"r","4","4")
    for label,minor in (("9","1"),("14","5"),("20","6"),("34","14"),("68","34"),("88","20")):
        add(old,label,minor)
    add(old,"136","68","68")
    for label,minor in (("272","136"),("360","88"),("720","360"),("808","88")):
        add(old,label,minor)
    assert len(crossings(old))==5
    new=compare(old,split(old,"6","20","5"),"6",old[9:],6)
    print("Before:",*values(old).values())
    print("After: ",*values(new).values())


if __name__=="__main__":
    main()
