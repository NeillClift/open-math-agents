"""Check the extra prerequisite roles in the star proof's finite scalar traces."""
from pathlib import Path
import sys


here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "star"))

from check_interval import canonical_candidate, scalar_stage


def verify():
    rows = spectra = traces_seen = 0
    extra = []
    for r in (0, *range(2, 32)):
        for c in range(27):
            if not canonical_candidate(r, c):
                continue
            rows += 1
            traces, totals, _, seed = scalar_stage(r, c)
            spectra += totals["spectra"]
            for weights, betas in traces:
                traces_seen += 1
                assert list(weights) == sorted(weights)
                for root, w in enumerate(weights):
                    if w < 2 or betas[root] != 0:
                        continue
                    # The root precedes each child, including for ties. A child
                    # can meet at most one ordinary anchor, hence introduces at most one.
                    children = [i for i in range(root + 1, len(weights)) if betas[i] <= 1]
                    if not children:
                        continue
                    assert len(children) == 1, (r, c, weights, betas, root, children)
                    # The second child must be outside this full light list.
                    # This makes its last prefix proper in every actual layout.
                    exponent = c + sum(weights) + sum(betas)
                    assert seed(exponent, len(weights)), (r, c, weights, betas, exponent)
                    extra.append((r, c, weights, betas, root, children[0], exponent))
    assert (rows, spectra, traces_seen) == (64, 392984, 27)
    assert extra == [
        (0, 1, (1, 2, 3, 3), (0, 0, 2, 0), 1, 3, 12),
        (2, 2, (2, 3, 3), (0, 2, 0), 0, 2, 12),
    ]
    for row in extra:
        print("Proper light-prefix seed:", row)
    print(rows, "scalar rows,", spectra, "spectra,", traces_seen, "exact-stage traces; "
          "both traces with a child closed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
