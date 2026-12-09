"""Adversarial checks for prefix projection, anchor absorption and many-root links.

Uses only ordinary independent sets followed by exact root factors. No tally
or graph-generation code is imported from the manuscript or its verifiers.
"""
from fractions import Fraction
from random import Random


def submasks(mask):
    current = mask
    while True:
        yield current
        if not current:
            break
        current = (current - 1) & mask


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def construct(rng):
    nroots = rng.choice((3, 4, 5))
    intervals = []
    ports = []
    # Each piece has either a single interval designated at both ends, or
    # distinct designated intervals, potentially intersecting in the middle.
    for piece in range(rng.choice((2, 3))):
        if rng.randrange(2):
            i = len(intervals)
            intervals.append((piece, 0, 8))
            ports.extend(((i, 0), (i, 8)))
            if rng.randrange(2):
                intervals.append((piece, 2, 6))
        else:
            i = len(intervals)
            intervals.extend(((piece, 0, rng.randrange(3, 7)),
                              (piece, rng.randrange(2, 6), 8)))
            ports.extend(((i, 0), (i+1, 8)))
            if rng.randrange(2):
                intervals.append((piece, 3, 5))
    ordinary = len(intervals)
    ports = [port if rng.randrange(5) else None for port in ports]
    while len(ports) < 2*nroots:
        ports.append(None)
    rng.shuffle(ports)
    weights = [rng.choice((0, 0, 0, 1, 2, 4)) for _ in intervals]
    roots = []
    for j in range(nroots):
        root = len(intervals)
        intervals.append((50+root, 0, 1))
        weights.append(rng.choice((2, 3, 7, 9)))
        for port in ports[j*2:j*2+2]:
            child = len(intervals)
            if port is None:
                intervals.append((100+child, 0, 1))
            else:
                v, x = port
                intervals.append((intervals[v][0], x, x))
            weights.append(rng.choice((1, 2, 7, 8)))
        roots.append((root, root+1, root+2))
    conflict = [0]*len(intervals)
    for i, (piece, a, b) in enumerate(intervals):
        for j, (other, c, d) in enumerate(intervals[:i]):
            if other == piece and max(a,c) <= min(b,d):
                conflict[i] |= 1 << j
                conflict[j] |= 1 << i
    return ordinary, roots, weights, intervals, conflict


def independent(mask, edges):
    return all(not edges[i] & mask for i in indices(mask))


class Engine:
    def __init__(self, ordinary, roots, weights, edges):
        self.ordinary, self.roots, self.weights = ordinary, roots, weights
        self.rows = []
        for selected in range(1 << ordinary):
            if not independent(selected, edges):
                continue
            ordinary_weight = sum(weights[i] for i in indices(selected))
            child_ok = sum(1 << i for _, a, b in roots for i in (a,b)
                           if not edges[i] & selected)
            self.rows.append((selected, ordinary_weight, child_ok))
        self.scale = sum(weights)

    def numerator(self, available, off_roots=0):
        # Unavailable roots relax their children, while off_roots here denotes
        # an explicit choice fixing the root unselected and forbidding children.
        result = 0
        for ordinary, ow, ok in self.rows:
            if ordinary & ~available:
                continue
            product = 1
            shift = self.scale - ow
            for k,(root,a,b) in enumerate(self.roots):
                if off_roots >> k & 1:
                    continue
                ew = sum(self.weights[c] for c in (a,b) if (available & ok) >> c & 1)
                children = 1
                for c in (a,b):
                    if (available & ok) >> c & 1:
                        children *= (1 << self.weights[c]) + 1
                shift -= ew
                if available >> root & 1:
                    shift -= self.weights[root]
                    product *= (1 << (ew+self.weights[root])) + children
                else:
                    product *= children
            result += product << shift
        return result


def isolate(vertices, edges):
    return sum(1 << x for x in indices(vertices) if not edges[x] & vertices)


def verify_shared_zero():
    # The ordinary vertex occupies both ends. The marked children have no
    # conflict with one another, so its full neighborhood fails the clique test.
    root = [(1, 2, 3)]
    incident = [12, 0, 1, 1]
    G = Engine(1, root, [0, 2, 1, 1], incident)
    F = Fraction(G.numerator(15), 1 << G.scale)
    flawed = Engine(0, [(0, 1, 2)], [2, 2, 2], [0, 0, 0])
    after = Fraction(flawed.numerator(7), 1 << flawed.scale)
    assert F == Fraction(45, 16)
    assert after == Fraction(89, 64) and after != F/2


def verify(seed=732641, cases=2500):
    rng = Random(seed)
    prefix_checks = branches = contained = shared = 0
    for _ in range(cases):
        no, roots, weight, intervals, edges = construct(rng)
        ordinary = (1 << no)-1
        full = (1 << len(weight))-1
        initial = Engine(no, roots, weight, edges)
        # Independent branch partition and projection/fiber bound with several
        # roots absent. Never project an orphan to a state forbidding its parent.
        missing = rng.randrange(1, 1 << len(roots))
        enabled = full ^ sum(1 << roots[i][0] for i in indices(missing))
        H = initial.numerator(enabled)
        total = Fraction()
        for excluded in submasks(missing):
            branch = initial.numerator(enabled, excluded)
            assert H <= branch << (2*excluded.bit_count())
            q = sum(weight[roots[i][0]] for i in indices(missing^excluded))
            total += Fraction(branch, 1 << q)
            branches += 1
        assert total == initial.numerator(full)
        zeros = sum(1 << i for i in range(no) if weight[i] == 0)
        def score(s):
            return isolate(zeros^s,edges).bit_count()-2*s.bit_count(), -s.bit_count()
        S = max(submasks(zeros), key=score)
        Z = isolate(zeros^S, edges)
        R = zeros ^ S ^ Z
        assert not any(edges[i] & R for i in indices(Z))
        for t in submasks(S):
            nbr = 0
            for i in indices(t):
                nbr |= edges[i]
            assert not t or (nbr & Z).bit_count() >= 2*t.bit_count()+1
        for t in submasks(R):
            assert isolate(R^t,edges).bit_count() <= 2*t.bit_count()
        U = full ^ (Z|R)
        adjusted = weight.copy()
        cut = edges.copy()
        for i in indices(U):
            _, a, b = intervals[i]
            for z in indices(edges[i] & Z):
                _, c, d = intervals[z]
                if a <= c <= d <= b:
                    cut[i] &= ~(1 << z)
                    cut[z] &= ~(1 << i)
                    adjusted[i] += 1
                    contained += 1
            assert adjusted[i] > 0 and (cut[i] & Z).bit_count() <= 2
        marked = sum((1 << a)|(1 << b) for _,a,b in roots)
        shared += sum((edges[z] & marked).bit_count()==2 for z in indices(Z))
        updated = Engine(no, roots, adjusted, cut)
        order = list(indices(U))
        rng.shuffle(order)
        cap = Z|R
        touched = 0
        previous = None
        for i in [None]+order:
            if i is not None:
                cap |= 1 << i
            orig = initial.numerator(cap)
            now = updated.numerator(cap)
            assert now == orig << (updated.scale-initial.scale)
            if previous is not None:
                delta = (cut[i] & Z) & ~touched
                exponent = adjusted[i]+delta.bit_count()
                assert now << exponent <= previous*((1 << exponent)+1)
                touched |= delta
            previous = now
            prefix_checks += 1
    return cases, branches, prefix_checks, contained, shared


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checker requires assertions.")
    verify_shared_zero()
    print("fixtures, branches, prefixes, absorbed incidences, shared anchors:", verify())
