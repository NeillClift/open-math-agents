"""Reproduce the exact and scalar gates used in the four-crossing pure-tail proof."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys


star = Path(__file__).resolve().parent.parent / "star"
sys.path.insert(0, str(star))
from check_interval import canonical_candidate, scalar_stage, residual_tables, check_trace


def test_scalar_and_exact():
    pairs = spectra = layouts = max_weight = 0
    for r in (0, *range(2, 32)):
        for c in range(27):
            if not canonical_candidate(r, c):
                continue
            pairs += 1
            traces, totals, tail, seed = scalar_stage(r, c)
            spectra += totals["spectra"]
            if traces:
                assert r <= 6
                tables = set(residual_tables(r))
                for weights, betas in traces:
                    assert all(weight <= 3 for weight in weights), (r, c, weights)
                    max_weight = max(max_weight, *weights)
                    check_trace(r, c, weights, betas, tables, tail, seed)
                    layouts += 1
    assert (pairs, spectra, layouts, max_weight) == (64, 392984, 27, 3)
    return pairs, spectra, layouts, max_weight


def test_symbols():
    checks = 0
    for q, e, d in product(range(2, 7), range(1, 11), range(1, 11)):
        c, x, y = (Fraction(1, 1 << i) for i in (q, e, d))
        product_mass = 1 + c * (1 + x) * (1 + y)
        choices = [c**root * x**i * y**j for root, i, j in product(range(2), repeat=3)
                   if root or not (i or j)]
        assert sum(choices) == product_mass
        assert product_mass == 1 + c * (1 + y) + c * x * (1 + y)
        assert 1 + c * (1 + y) <= 2 * (1 + y)
        if e < q:
            assert (1 + x) * (1 + y) - 1 > c * (1 + x) * (1 + y)
        if e == q:
            assert sum(choices) == 1 + c + c*y + c*c*y + c*c
        if q >= 3 and q < min(e, d):
            # Every choice of three unrelated raw weights can place graph
            # vertices before, after or between these three special symbols.
            for others in ((1,), (4, 5), (q, e, d), (d+1,)):
                order = sorted(enumerate((q, e, d, *others)), key=lambda x: x[1])
                for start in range(len(order) - 1):
                    # All members of the seed retain their position; the
                    # remaining suffix is sorted by raw weight as above.
                    for beta_a, beta_b in product(range(3), repeat=2):
                        (a, wa), (b, wb) = order[-2:]
                        if (a < 3 and beta_a) or (b < 3 and beta_b):
                            continue
                        actual = [idx for idx, raw in order]
                        if wa + beta_a > wb + beta_b:
                            actual[-2:] = [b, a]
                        assert actual.index(0) < min(actual.index(1), actual.index(2))
                        assert actual[:start] == [idx for idx, _ in order[:start]]
        checks += 1
    return checks


def test_boundaries():
    for u in range(1, 130):
        for e, d in product(range(1, 6), range(0, 6)):
            p = u << e
            b = p + u
            n = ((2*p+b) << d)+b
            c = Fraction(1, 1 << e)
            y = Fraction(1, 1 << d)
            assert Fraction(n, (1 << (e+d))*u) == 2+(1+c)*(1+y)
            for q in range(1, 5):
                assert (p << q)+2*b == (p << q)+2*p+u+u
    u = 3*5*513*8193
    b = 33*u
    n = 558113*u
    assert (u, n, n.bit_count()) == (63045135, 35186309430255, 24)
    for omitted, population, distance in ((b, 20, 15), (1025*u, 20, 10)):
        projected = n-omitted
        assert projected.bit_length()-1 == 44
        assert omitted.bit_count() == population
        assert projected.bit_length()-omitted.bit_length()+1 == distance


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Rows, spectra, exact traces, largest surviving light weight:",
          test_scalar_and_exact())
    print("Core examples passed:", test_symbols())
    test_boundaries()
