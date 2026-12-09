# Two nonstar steps in a Knuth–Stolarsky construction

**Two-site result, 8 December 2026.** The [shared middle interval proof](two-site-interface.md) now gives the construction inequality for every parent-labelled chain with at most two missing predecessors. It uses the project's earlier computer-assisted results, which await independent review. Unrestricted KS remains open.

Research update, 8 December 2026. Fix both parents at each addition in a live, strictly increasing chain of length $L$ ending at $n$. A nonstar step omits the immediate predecessor. The assertion here is $\nu(n)\le2^{L-\lambda(n)}$. A shortest chain in the stated class gives ordinary KS for its endpoint. General two-site KS remains open. The broad results use the [one-site proof candidate](one-nonstar-step.md), including its computer-assisted star-chain foundation. The elementary two-block calculation below has a separate proof.

**Nearby-prefix follow-up.** The [boundary analysis](nearby-prefix.md) gives an ancestry exchange and a way to combine two distinct side operands before estimating their population. A failed combined bound forces a run of doublings. The [labelled endpoint 526538](d2-side-sum.md) reaches the previous last-site residual and distinguishes the two estimates. The [two-side proof](two-side-closure.md) closes the entire two-addition case, including the pure-doubling prefix and its first-step exception. The remaining two-site case has one earlier operand in the addition from $w$ to $u$.

**One-addition follow-up.** In the remaining case an ancestral operand must reach the boundary value in the fewest steps allowed by doubling. The [proof, examples and open case](one-side-growth.md) give the possible deviations, a way to bound the three contributions from earlier cuts, and a sufficient test for every continuation of a specified prefix. The [finite census](prefix-census.md) covers all such prefixes through index 12 with no suffix-length limit.

## Which cases close?

* **A single parent occurrence crosses both missing sites.** Cut at the *last* missing site. The part of any backward path after its crossing is encoded by a star suffix; its earlier physical prefix contains at most one hole. Their actual constructions bound the population of individual crossings and of nested pairs. An exception would force exactly four crossings, the local pattern $P,b=P+u,2P$, and two further uses of $b$. All four left endpoints would be $P$ or $b$, beyond the first missing predecessor or at its index. That rules out the hypothesized shared crossing at every length. The proof also derives a necessary last-site configuration for a least ordinary counterexample with a shortest representative minimizing its number of holes. [Detailed proof](mass-last-site.md) · [Separate audit of the physical branch bounds](census-last-site-audit.md)
* **Three crossing occurrences at either site.** Rebuild the bypassed additions at their unique use. The new chain reaches the same endpoint with at most one missing predecessor. [Exchange and controls](bridge-exchange.md)
* **Consecutive missing sites.** If their outputs are $X,Y$, split the endpoint into paths avoiding $X$ and paths through it. Both branches save enough additions to pay for their possible loss of binades. No bound on suffix length or on later references to old entries is needed. [Proof, including the example $66=28+38$](bridge-adjacent.md)
* **A single input separates the sites.** The one-site reasoning survives serial composition, including when the product enters an extra binade. The example $47^2=2209$ shows why separate applications of the numerical one-site inequality would fall short. [Proof for any finite number of such blocks](census-series-proof.md)
* **A coupled family without a separating input.** Two four-crossing constructions can pass both $u$ and an earlier $w$ through an intervening $u+w$. When the two blocks have the doubling and two-return form in the note, their exact transfer is a sum of two products. A direct dyadic population bound works for arbitrary indicated doubling lengths. The smallest displayed example has $4057=47^2+42\cdot44$. [Explicit parent graph and elementary proof](census-coupled-echo.md)

## The next unresolved case

In the remaining four-crossing pattern the only optional first step on the way from $u$ to $P$ is $U=u+w$. A pure run from $u$ permits serial composition. Otherwise the full-cost case requires $u/2<w<u$, the earlier missing site can be placed at or before $w$, and the steps immediately after $U$ double to $P$. Write $d$ for the number of additions from $w$ to $u$. These additions form $u=w+\sum_i t_i$ with all side operands strictly earlier than $w$. The expansion by these operands settles $d\ge3$, and also $d=2$ with equal side operands. The two-addition case with distinct side operands is now covered by the [two-side proof](two-side-closure.md). The unresolved case has one intervening addition. [Reduction and budgets](mass-last-site.md)

There is a further numerical requirement. If $F,G$ count endpoint paths through $2P,b$, then $n=P(2F+G)+uG$, and replacing both later uses of $b$ by $P$ removes exactly $uG$. Both resulting contributions admit at-most-one-site constructions. An unresolved endpoint has to satisfy
$$
  2^k\le n<2^k(1+u/(2P))<(7/6)2^k,\qquad \nu(uG)>k-\lambda(uG),\qquad k=\lambda(n).
$$
On 56,730 test constructions the binade and carry tests covered 55,799. They both miss a labelled chain to 4151, which satisfies the construction bound. [Boundary proof and controls](two-port-edge.md)

## Proof checks and limits

The checks distinguish labelled parents, including parallel occurrences of the same parent. Finite samples exercise identities and exchanges; the population results use the arguments in the notes.

| Check | Command from this directory | Result |
|---|---|---|
| Last-site physical prefixes and pairs, cumulative through length 9 | python mass_last_site_check.py 9 | 904,583 live labelled chains, 143,020 with exactly two missing sites, 133,922 with a shared crossing |
| Exchanges and adjacent decompositions at length 9 | python bridge_exchange.py --depth 9 | 133,453 live two-site chains at this length, 86,404 consecutive |
| Serial factors and joint light placements | python census_series.py | 729 actual two-block products, 20 active placements in 27 light traces, no two disjoint active placements |
| Two blocks passing two values | node census_coupled_echo.js | 15,625 parameter combinations, including 12 in the upper binade |
| Deleting individual edges | python edge_deletion.py --depth 9 | 52,434 sampled occurrences, and 56,021 two-site graphs meeting the direct shared-edge certificate |
| Binade boundary | python two_port_check.py | 52,864 same-binade cases, another 2,935 covered by carries, 931 missed this pair of tests |

The [edge deletion bound](edge-contribution.md) also gives an elementary condition on every live occurrence of any least ordinary violating target: its contribution must be at least $n-2^{\lambda(n)}+1$. Applying it to a restricted class requires showing that its branches stay in the classes for which bounds are available. The last-site construction does this for $D=uG$. Neither checked small populations nor coincident optimal small-step counts are used to infer a statement about untested targets.

**Paired descent, 8 December 2026.** The [two-input proof and handoff](two-live-values.md) now cover every normalized one-addition suffix with at least two doublings between the last hole and the first reuse of the saved value, for arbitrary prefix length. The residual case has one such doubling, a narrow binade range, and a first nonstar step that skips exactly one entry.
