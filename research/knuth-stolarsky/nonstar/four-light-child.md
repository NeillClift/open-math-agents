# A light child closes the boundary transfer for equal spacings

In the notation of [the two-boundary transfer](four-boundary-transfer.md), its conclusion holds for **$q\ge2,\ e\ge q,\ D\ge q$**. The prefix addition $u+w$ and the suffix return $V+X$ may both be present. This is conditional on the computer-assisted star interval proof. The argument below checks the changes for equal weights and closes the sole new finite case.

In the three-position description, the root has raw weight $q$, is isolated, and touches no ordinary anchors. Each child initially has at most one base neighbor. Removing simplicial zeros or absorbing contained anchors can increase a child's weight; neither operation creates an incidence with a new anchor. Consequently every child still has raw weight at least $q$ and touches at most one ordinary anchor. This also verifies that the enlarged class is preserved in the minimality argument of the boundary transfer.

Order the positives by nondecreasing raw weight, putting the root before either child in a tie. Every initial segment is closed under prerequisites. The last-two interchange in the propagation argument orders the last pair by raw weight plus the number of private untouched anchors. A root has zero such anchors. Against a child its score is at most the child's; keep the root first in a tie. All prefixes used in the source propagation and its terminal estimate remain closed. The other endpoint, essentiality, grade, and conditional numerator arguments are those of the boundary transfer.

The [scalar verifier](check_four_light_child.py) checks all 27 light traces that the original scalar stage sends to its exact graph calculation. On a trace with no child the original exact graph layouts suffice. If a child occurs it follows a root of weight at least two that introduced zero ordinary anchors. The child can introduce at most one anchor. These necessary conditions, even allowing every qualifying later index to be a child, leave just two traces. The indices in the last two columns start at one.

| Residual zeros $r$ | Normalized binade $C$ | Light weights | Newly touched anchors | Root | Only possible child |
|---:|---:|---|---|---:|---:|
| 0 | 1 | 1, 2, 3, 3 | 0, 0, 2, 0 | 2 | 4 |
| 2 | 2 | 2, 3, 3 | 0, 2, 0 | 1 | 3 |

There are two actual children. On either trace the child at the other position cannot belong to the full light list. Hence the full list is a **proper** prefix, even when its final entry is a child. Its exponent $E=C+\sum w_i+\sum\beta_i$ is 12 on each row. With $t$ the length of the list, the propagation seed

$$
                  6\ \le E\ \le 2^{t+1+r-C}
$$

holds with right side 16 on both rows. It excludes every continuation, regardless of the exact mass or layout of the light prefix. Essentiality already rules out a proper prefix reaching the target binade. Thus the two traces require no new enumeration of graph layouts.

Run the supplementary checker with Python 3 and assertions enabled. It calls the original scalar routines on all 64 candidate parameter pairs, checks 392,984 spectra and the 27 resulting traces, locates every possible root and child, and checks both seed inequalities. The original exact checker remains the dependency for the traces without a light child.
