# A prerequisite with two boundary conflicts

This note proves a weighted polynomial bound that allows two ordinary interval vertices to conflict with the two children of a common prerequisite. The children may have smaller weights than their prerequisite. The computational input is the [weighted interval proof and verifier](../star/proof.md), with 20 additional role assignments checked by [check_four_relaxed.py](check_four_relaxed.py). The result is conditional on the correctness of that computer-assisted argument.

## Statement

Let $L,R$ be disjoint weighted interval graphs with nonnegative integer weights. Each side may have one distinguished vertex, $v$ in $L$ and $w$ in $R$. If present, it has a private site at the exterior end of its component representation, so an interval extending outward from that site can touch it alone. This hypothesis is retained by induced subgraphs in which the distinguished vertex survives. A missing distinction makes the corresponding vertex deletion the identity.

Write $A_L=P(L)$, $A_{L-v}=P(L-v)$ and similarly on the right, with $P(G)$ the weighted independent-set sum including the empty set. Put $h=|L|+|R|$, $c=2^{-q}$, $x=2^{-e}$ and $y=2^{-D}$, where $q\ge2$ and $e,D\ge1$. Define

$$
 A=A_L A_R,\qquad
 J=(A_L+xA_{L-v})(A_R+yA_{R-w}),\qquad F=A+cJ .
$$

Then $\nu(F)\le2^{h+3-\lambda(F)}$. As usual $\lambda$ denotes the floor binary logarithm and $\nu$ the population in the terminating expansion of a positive dyadic.

Introduce a root of weight $q$ with children of weights $e,D$. A selected child requires a selected root. The root has no ordinary conflicts. Each child conflicts only with its own distinguished vertex, when present. The ordinary vertices must be independent on each side. The resulting weighted sum is $F$. The two ordinary leaves obtained by making the children available without the root give the weighted sum $J$. They can be appended at private exterior sites, so $J$ is an interval polynomial on $h+2$ vertices. No interval representation is assumed for the three-symbol prerequisite itself.

## The bound that allows arbitrary orders

Write $k=\lambda(A)$ and $V=2^{h-k}$. Since $A\le J\le(1+x)(1+y)A\le9A/4$, we have $A\le F<2A$. The interval theorem gives $\nu(A)\le V$, $\nu(J)\le4V$. If $\lambda(F)=k$, these pay at most $5V$ against the budget $8V$. Otherwise put $C_0=\lambda(F)=k+1$. If $J\ge 2^{C_0}$, the improved bound $\nu(J)\le2V$ again suffices against $4V$. Thus any counterexample satisfies

$$
                                J<2^{C_0}.
$$

When an ordering puts a child before its root, let the child be freely available until the root is first included in the prefix. Once the root is available, require it for every selected child. Retain all conflicts between available vertices throughout. This is precisely projection of full choices onto the available positions: absent ordinary vertices may be unselected and an absent root may be selected to extend a choice containing a child. In particular projection of choices between any two nested sets of positions preserves admissibility. Every prefix missing the root has weighted mass at most $J$, even if it already contains both children. This is the extra inequality needed below.

## Why the other proper prefixes stay below the threshold

Fix $q,e,D$. Choose a counterexample minimizing $h$ over all interval pairs with optional exterior distinguished vertices. Ordinary deletion and the ordinary part of links stay in this class. Forbid one ordinary vertex with $d$ ordinary neighbors and $b$ child neighbors, where $b=0$ or $1$. If its deletion retained binade $C_0$, the deletion would have population at most $2^{h+2-C_0}$ by minimality. From the deletion project away its neighbors; only ordinary vertices and possibly a child are removed. This projection preserves prerequisites and loses a factor at most $2^{d+b}$ in the mass, by counting fibers and using activities at most one. Thus the **unshifted** link in the selected branch has binade at least $C_0-d-b$.

For $b=0$ the link is again a smaller pair with all three symbols. For $b=1$ it has one child left. That child's side has a two-vertex clique of weights $q$ and $q$ plus the remaining child's weight, consisting of the root-only and root-plus-child alternatives. Only the second clique vertex touches its ordinary distinguished vertex. Such a clique is realized by placing one interval out through the private site and the other farther out. Without a distinction it is isolated from the ordinary side. Hence the link is an interval polynomial. In both cases it has the budget of $h+3-1-d-b$ vertices. The selected branch therefore costs at most the other $2^{h+2-C_0}$. This proves that forbidding any ordinary vertex lowers the binade.

Forbidding the left child leaves $B=A_L[(1+c)A_R+cyA_{R-w}]$, represented using a two-vertex clique as above. The selected branch is $cx$ times $K=A_{L-v}(A_R+yA_{R-w})$, an interval polynomial on $h-\delta_v+1$ vertices, where $\delta_v$ is one if $v$ exists and zero otherwise. Deleting $v$ divides the left mass by at most $2^{\delta_v}$, and

$$
 \frac{(1+c)A_R+cyA_{R-w}}{A_R+yA_{R-w}}
   =c+\frac{A_R}{A_R+yA_{R-w}}\le2 .
$$

Thus $B/K\le2^{1+\delta_v}$. If $B$ retained the binade, both the clique branch and the selected branch would cost at most $2^{h+2-C_0}$. This excludes the case and works also on exchanging sides. With the root present, every proper prefix thus has mass below threshold by ordinary or child deletion. With the root absent this follows from $J<2^{C_0}$. The argument covers the empty ordinary graph.

## Transfer of the star proof

The following checks refer to the [local proof](../star/proof.md).

1. **Zero decomposition and grades (lines 25–65).** There are always three true positives, so the step using a simplicial zero to exclude an all-zero minimal example is unnecessary. Decompose the zeros on the ordinary interval sides into $S,Z,R_0$ exactly as in the star proof. Each child meets at most one ordinary anchor, so its contribution to $\sum\max(0,d_i-1)$ is zero. Adding it to a selected set cannot reduce the union of touched anchors. The root touches none. All three grades are positive. Therefore the grade product (2), and the original spanning-factor bound on the residual zero graph $R_0$, hold. For the conditional estimates (3) and (6), fixing outside assignments can restrict which inside assignments occur, but the same denominators, multiplicity bounds, and counts of possible summands still apply. These parts of the proof only enlarge to all subsets. Their rank bounds and omitted-tail estimates hold unchanged.

2. **Absorbing containment (lines 67–71).** Absorb ordinary incidences inside each interval side as before. A distinguished ordinary anchor touched by a child cannot be contained in another ordinary interval because its private exterior site occurs in no such interval. Therefore no removed incidence is counted a second time by a selected child. For all other anchors the ordinary containment argument is unchanged. Leave the children's own incidences in place. The conditional expansion of every relaxed prefix is preserved. All positive vertices meet at most two anchors, and a child meets at most one. Proper relaxed prefixes have normalized mass below threshold.

3. **Suffix propagation (lines 73–103).** For any prefix, project each allowed choice onto it, keeping ordinary exclusions. Permit all choices on the omitted suffix except its assigned ordinary-anchor restrictions. The product upper bound (5) follows just as before. The argument also works on every partial suffix. For the final pair retain their common ordinary-anchor restrictions when bounding their joint factor. The rank comparison, the comparison of sorted numerical shifts, and the possible exchange of the last two suffix positions thus use exactly their original inequalities. Every ordering works, even if a child is introduced before its root, since projected choices are always allowed in the earlier relaxed prefix.

4. **Final excess (lines 103–109).** Prefix masses can decrease at the step introducing the root. Only upper inequalities are needed. In the source notation let $S$ be the sum of raw weights of the preceding positives and let $a$ be the final raw weight. Remove the globally free ordinary anchors first as in the source. Write the unnormalized relaxed preceding mass as $P_0=2^bY^\circ$, separating its $b$ free ordinary anchors. The final choices omitting the final positive contribute at most $P_0$, including when previously allowable orphans become forbidden. A choice using the final positive projects to a relaxed prefix choice with every one of those $b$ free anchors unavailable; all are neighbors of the final positive. Its unshifted link therefore has mass at most $Y^\circ$. Essentiality and the dyadic lattice give
$$
 2^{S+a}(F-2^{C_0})
 \le 2^{S+a}(P_0-2^{C_0})+2^S Y^\circ
 \le -1+2^S Y^\circ .
$$
Here $F$ and its threshold are scaled together if any globally isolated anchors were removed. This is the same terminal excess bound used in propagation and by the finite checker. No equality between the mass of a relaxed preceding prefix and the actual deletion at the last step was used.

5. **Scalar and exact verification (lines 111–143).** Every proper relaxed prefix satisfies the threshold clip. Every subsequent relaxed mass is bounded by the previous relaxed mass times the original next-position product bound, even at the root step. Thus all scalar tests for attaining a seed, ruling out a suffix and bounding final excess carry over. The surviving 27 raw-weight/anchor-count traces are the same. If the root is heavy, or if there is no light child, all light prefixes have ordinary graph semantics. The heavy suffix bound allows all its choices. Otherwise mark the light root and one or two light children at *any* distinct indices of a trace, including children before the root. Its raw weight is at least two and it introduces zero fresh anchors. A child introduces at most one. There are 20 such extra trace-role assignments. In the exact independence sum suppress orphan-child assignments only when the root index is already present. Every graph actually arising is among the tested ordinary layouts because their unrestricted conflicts, residual neighbors and previously used ordinary anchors include the allowed incidences. The same layout checker excludes every endpoint or continuation using these relaxed prefix masses. For a prefix reaching threshold, essentiality precludes any omitted positive, and its mass at a genuine full endpoint is the true $F$. For a prefix below threshold, its mass upper bound on extensions is valid in every ordering as proved above.

The verifier reports 64 parameter rows, 392,984 scalar spectra, 27 original exact traces and 20 additional marked traces, all closed. This contradicts a least counterexample and proves the statement for arbitrary indicated weights. Application to an addition chain separately requires the claimed two-port factorization, the vertex count, and the exact powers-of-two normalization. This abstract argument assumes those inputs when used on chains.
