"""Direct weighted-choice controls for roots sharing an ordinary interval piece."""

from fractions import Fraction
from itertools import combinations, product


def masks(items):
    for size in range(len(items)+1):
        for subset in combinations(items, size):
            yield frozenset(subset)


class System:
    def __init__(self, ordinary, roots):
        # An ordinary interval is (piece, left, right, weight).
        # A child is (name, weight, port). A port is (interval name, 'L'/'R').
        self.ordinary = ordinary
        self.roots = roots
        self.weights = {v: row[3] for v,row in ordinary.items()}
        self.conflicts = set()
        self.parent = {}
        self.ports = {}
        for a,b in combinations(ordinary, 2):
            p,l,r,_ = ordinary[a]
            pp,ll,rr,_ = ordinary[b]
            if p == pp and max(l,ll) <= min(r,rr):
                self.conflicts.add(frozenset((a,b)))
        ends = set()
        for root,(q,children) in roots.items():
            assert q >= 2 and len(children) == 2
            self.weights[root] = q
            for child,w,port in children:
                assert w >= 1
                self.weights[child] = w
                self.parent[child] = root
                if port is None:
                    continue
                v,end = port
                piece,l,r,_ = ordinary[v]
                coord = l if end == "L" else r
                assert (piece,end) not in ends
                ends.add((piece,end))
                for name,(group,left,right,_) in ordinary.items():
                    if group == piece and name != v:
                        assert (coord < left) if end == "L" else (right < coord)
                self.ports[child] = v
                self.conflicts.add(frozenset((child,v)))

    def mass(self, off=(), on=(), relaxed=()):
        """Enumerate the actual subsets, enforcing the surviving prerequisites."""
        off, on, relaxed = set(off), set(on), set(relaxed)
        assert off.isdisjoint(on)
        vertices = list(self.ordinary) + list(self.roots) + list(self.parent)
        order = {v:i for i,v in enumerate(vertices)}
        earlier = {v:0 for v in vertices}
        for edge in self.conflicts:
            a,b = sorted(edge,key=order.get)
            earlier[b] |= 1 << order[a]
        scale = sum(self.weights.values())

        def visit(k, selected, weight):
            if k == len(vertices):
                return 1 << (scale-weight)
            v = vertices[k]
            total = 0 if v in on else visit(k+1,selected,weight)
            parent = self.parent.get(v)
            allowed = parent is None or parent in relaxed or selected & (1 << order[parent])
            if allowed and v not in off and not selected & earlier[v]:
                total += visit(k+1,selected | (1<<k),weight+self.weights[v])
            return total

        return Fraction(visit(0,0,0),1 << scale)

    def reduce(self, ordinary_off=(), child_off=(), root_flags=None):
        """Build the class member for an unshifted branch, including cliques."""
        root_flags = root_flags or {}
        # Give each old site a left and a right copy. Intersection still means
        # sharing an old site. Opposite ports are now distinct even on [x,x].
        ordinary = {v: (piece, 2*l, 2*r+1, w)
                    for v, (piece,l,r,w) in self.ordinary.items()
                    if v not in ordinary_off}
        roots = {}

        def put_child(label, weight, port, companion=None):
            if port is None:
                group = object()  # fresh even if the caller used similar names
                ordinary[label] = (group,0,1,weight)
                if companion:
                    other,q = companion
                    ordinary[other] = (group,0,0,q)
                return
            v,end = port
            group,l,r,_ = ordinary[v]
            coord = l if end == "L" else r
            outer = coord + (-2 if end == "L" else 2)
            if companion:
                other,q = companion
                ordinary[label] = (group,min(coord,outer),max(coord,outer),weight)
                ordinary[other] = (group,outer,outer,q)
            else:
                ordinary[label] = (group,coord,coord,weight)

        for root,(q,children) in self.roots.items():
            later = []
            for c,w,port in children:
                if c in child_off:
                    continue
                if port and port[0] not in ordinary:
                    port = None
                later.append((c,w,port))
            if root_flags.get(root) is False:
                continue
            if root_flags.get(root) is True:
                for c,w,port in later:
                    put_child(c,w,port)
            elif len(later) == 2:
                roots[root] = (q,later)
            elif len(later) == 1:
                c,w,port = later[0]
                put_child(c,q+w,port,(root,q))
            else:
                ordinary[root] = (object(),0,0,q)
        return System(ordinary,roots)


def check(g):
    N, full = len(g.weights), g.mass()
    deletion_checks = 0
    for v in g.ordinary:
        neighbors = {b for edge in g.conflicts if v in edge for b in edge if b!=v}
        ordinary = set(g.ordinary) & neighbors
        children = set(g.parent) & neighbors
        deletion = g.mass(off=[v])
        dl = g.reduce(ordinary_off=[v])
        link = g.reduce(ordinary_off=ordinary|{v},child_off=children)
        J = link.mass()
        assert len(dl.weights) == N-1 and dl.mass() == deletion
        assert len(link.weights) == N-1-len(neighbors)
        assert deletion + J/(1<<g.weights[v]) == full
        assert deletion <= (1 << len(neighbors))*J
        deletion_checks += 1
    for c,r in g.parent.items():
        v = g.ports.get(c)
        blocked = [] if v is None else [v]
        deletion = g.mass(off=[c])
        dl = g.reduce(child_off=[c])
        link = g.reduce(ordinary_off=blocked,child_off=[c],root_flags={r:True})
        J = link.mass()
        assert len(dl.weights) == N-1 and dl.mass() == deletion
        assert len(link.weights) == N-2-len(blocked)
        assert deletion + J/(1 << (g.weights[c]+g.weights[r])) == full
        assert deletion <= (2 << len(blocked))*J
        deletion_checks += 1
    root_branches = 0
    for missing in masks(list(g.roots)):
        if not missing:
            continue
        H = g.mass(off=missing,relaxed=missing)
        total = 0
        for selected in masks(sorted(missing)):
            branch = g.reduce(root_flags={r:r in selected for r in missing})
            subtotal = branch.mass()
            assert len(branch.weights) == N-3*len(missing)+2*len(selected)
            assert H <= 4**(len(missing)-len(selected))*subtotal
            total += subtotal/(1 << sum(g.weights[r] for r in selected))
            root_branches += 1
        assert total == full
    return deletion_checks,root_branches


def check_representation():
    # Both free children can be selected when the shared marked zero is absent.
    ports = [("a",1,("z","L")), ("b",1,("z","R"))]
    singleton = System({"z":("p",0,0,0)}, {"r":(2,ports)})
    assert singleton.mass() == Fraction(45,16)
    assert singleton.reduce(root_flags={"r":True}).mass() == Fraction(13,4)
    check(singleton)
    different_roots = {"r":(2,[ports[0],("c",1,None)]),
                       "s":(3,[ports[1],("d",1,None)])}
    check(System({"z":("p",0,0,0)}, different_roots))

    # Piece identifiers are arbitrary. An isolated replacement gets its own
    # piece even when a user-supplied name matches our old naming convention.
    free = [("a",1,None), ("b",1,None)]
    named = System({"z":("isolated a",0,1,0)}, {"r":(2,free)})
    assert named.mass() == Fraction(25,8)
    assert named.reduce(root_flags={"r":True}).mass() == Fraction(9,2)
    check(named)


def check_nonmonotone_prefix():
    children = [("a",1,None), ("b",1,None)]
    g = System({"u":("U",0,0,2), "v":("V",0,0,2)}, {"r":(2,children)})
    masses = (g.mass(off=["r","u","v"],relaxed=["r"]), g.mass(off=["u","v"]),
              g.mass(off=["v"]), g.mass())
    assert masses == (Fraction(9,4), Fraction(25,16), Fraction(125,64), Fraction(625,256))


def fixtures():
    for shape, flipped, pattern in product(range(5),range(2),range(4)):
        a = {"v":("left",0,3,pattern%3),"w":("right",0,3,(pattern+1)%3)}
        if shape in (0,1):
            a["s"] = ("middle",0,5,shape)
            a["inner"] = ("middle",2,3,pattern%2)
            p1,p2 = ("s","L"),("s","R")
        else:
            a["s"] = ("middle",0,3,pattern%2)
            a["t"] = ("middle",shape-1,5,(pattern+1)%3)
            p1,p2 = ("s","L"),("t","R")
        ends = [("v","R"),p1,p2,("w","L")]
        if pattern == 2:
            ends[1] = None
        if pattern == 3:
            ends[0] = ends[3] = None
        if flipped:
            # Both children of A may be lost when selecting the shared vertex.
            ends[0],ends[2] = ends[2],ends[0]
        roots = {"A":(2,[("a",1,ends[0]),("b",2,ends[1])]),
                 "B":(3,[("c",1,ends[2]),("d",3,ends[3])])}
        yield System(a,roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these controls.")
    check_representation()
    check_nonmonotone_prefix()
    rows = deletions = branches = 0
    for system in fixtures():
        d,b = check(system)
        rows += 1
        deletions += d
        branches += b
    print(f"{rows} shared-piece systems, {deletions} deletion/link checks, "
          f"{branches} missing-root branches; both representation regressions passed")
