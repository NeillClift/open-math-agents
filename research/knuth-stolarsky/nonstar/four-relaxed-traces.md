# A short independent check of the marked traces

The primary certificate for [the two-boundary prerequisite](four-relaxed-prefix.md) checks 20 extra placements on the original scalar traces. Here is a second way of disposing of them. It still uses the original scalar and propagation arguments and the bound on all proper relaxed prefixes from that note.

Write $K=2^C$ for the normalized threshold. Call the normalized mass with the whole base graph but no special symbols $B$; call its mass with the two children freely available and no root $J$. Thus the full normalized mass is $B+2^{-q}J$. In a putative counterexample $J<K$ and $q\ge2$. Every proper relaxed prefix is below $K$, including those without the root.

The table lists every surviving scalar trace with a possible root and at least one possible light child. Indices start at one. Each row permits either one or two of the listed child indices, giving 20 marked placements altogether. The last column tests the seed $6\le C+\sum w+\sum\beta\le2^{t+1+r-C}$, with $t$ the light-list length. To reproduce the table, run the loops over $(r,C)$ and $\mathrm{scalar\_stage}(r,C)$ in [the checker](check_four_relaxed.py), group its role assignments by root on each trace, and take the union of their child indices.

| $r,C$ | Weights | Newly touched anchors | Root | Possible children | Seed |
|---|---|---|---:|---|---|
| 0,1 | 1,1,2 | 0,0,0 | 3 | 1,2 | no |
| 0,1 | 1,1,3,3 | 0,1,2,0 | 4 | 1,2 | yes |
| 0,1 | 1,1,3,3 | 1,0,2,0 | 4 | 1,2 | yes |
| 0,1 | 1,2,3,3 | 0,0,2,0 | 2 | 1,4 | yes |
| 0,1 | 1,2,3,3 | 0,0,2,0 | 4 | 1,2 | yes |
| 2,2 | 1,2 | 0,0 | 2 | 1 | no |
| 2,2 | 1,3,3 | 1,2,0 | 3 | 1 | yes |
| 2,2 | 2,3,3 | 0,2,0 | 1 | 3 | yes |
| 2,2 | 2,3,3 | 0,2,0 | 3 | 1 | yes |
| 3,3 | 1,3,3 | 0,2,0 | 3 | 1 | yes |

A row with the seed closes whenever the entire light list is a proper prefix. In particular this applies when exactly one child is light, since there are two children. To address the other cases:

- On the first row the two positions preceding the root have unit weight, meet no ordinary anchors, and have no residual zeros. Even if they conflict, the empty choice and their two singletons give relaxed mass at least $1+1/2+1/2=2=K$. This contradicts proper-prefix essentiality.
- On the sixth row the residual zero graph on two vertices is an edge. Its empty positive selection contributes three independent sets. The first light position is necessarily the child. It has no ordinary anchor, and has at most one neighbor in the entire ordinary graph. Its singleton therefore contributes at least $(1/2)\cdot 2=1$, since deleting at most one endpoint of the residual edge leaves at least two independent sets. The relaxed prefix reaches $4=K$, again impossible.
- If a seeded light list is the full set of positives, then both children must lie on it. The table leaves only the four-position rows with $r=0,C=1$. After deleting all three special symbols, exactly one base positive remains. Its raw weight was three and it introduced two new anchors, so it meets exactly two ordinary anchors. All other base choices are independent ordinary zeros. In normalized units $B=1+2^{-3-2}=33/32$. Hence the full mass is strictly below $33/32+(1/4)2<2=K$, contrary to its binade.

This closes every row even when a child appears before its root and before the root's prerequisite rule becomes active.
