# Serial compositions of one-nonstar addition chains

8 December 2026. Conditional research deduction from the computer-assisted star proof and its one-site extension. The result concerns the length of the indicated construction. No factor or product need be optimal.

**Result.** Concatenate any finite list of parent-labelled chains, each having at most one missing predecessor, by using the endpoint of one as the initial value of the next. If the composite chain has $L$ additions and endpoint $n$, then $\nu(n)\le 2^{L-\lambda(n)}$. In the two-site case this covers a chain with an intermediate value after the first and before the second missing site such that every later parent is that value or a more recent one. Merely having no *single* jump covering both missing sites does not guarantee this separation.

For example, concatenate two copies of $1,2,4,5,8,16,21,42,47$, using $8=4+4$ and subsequently using 5 at both 21 and 47. The result is

    1 2 4 5 8 16 21 42 47 94 188 235 376 752 987 1974 2209

Both nonstar sites have four crossing occurrences. The product enters the next binade: $\lambda(47^2)=11>2\lambda(47)=10$. Simply multiplying the two construction bounds would lose a factor of two. The point of the proof is to carry the other factor inside the population estimates.

## The product of the reduced forms

For a finite weighted interval graph $G$, let $P(G)=\sum_{S}2^{-w(S)}$ over independent subsets. A reduced four-crossing factor has mass $F_i=A_i+c_iJ_i$, where $c_i=2^{-q_i}$, $q_i\ge2$. Its $A_i$ is the ordinary mass of two disjoint interval graphs on a total of $h_i$ vertices. Each side has an optional distinguished interval with a private exterior site. The mass $J_i$ is the ordinary interval mass after adding two positive vertices, each conflicting only with its distinguished interval when present. In $F_i$, selecting either of those vertices requires a common additional vertex of weight $q_i$. Their two weights are at least one. Thus
$$
                 A_i\le J_i\le (3/2)^2 A_i<4A_i .
$$
All components of different factors are disjoint. Allow an additional ordinary interval graph of mass $A_0$ on $h_0$ vertices. We claim
$$
 P=A_0\prod_{i=1}^m F_i,\quad N=h_0+\sum_i(h_i+3)
 \quad\Longrightarrow\quad \nu(P)\le2^{N-\lambda(P)} .
$$

Induct lexicographically on the number $m$ of roots and the total number of ordinary positions. The base with no root is the weighted interval theorem. In a least violation put $k=\lambda(P)$, $K=2^k$. A prefix is a set of *available* positions. As in the one-root proof, while a root is unavailable its children are individually permitted without that prerequisite. Once the root is available both children again require its selection. Ordinary conflicts are always enforced. This rule applies separately in every component. Projection of a full or partial admissible choice to any smaller availability set is admissible there.

**Missing roots.** Let $T\ne\varnothing$ be the set of missing roots, $t=|T|$. Even if all other positions are available the relaxed mass is at most
$$
 H=A_0\prod_{i\in T} J_i\prod_{i\notin T}F_i .
$$
If $H\ge K$, expand the true factors indexed by $T$ into their $2^t$ choices $A_i$ or $c_iJ_i$. A term with $s$ selected $J_i$, after removing its dyadic coefficient, has $N-3t+2s$ positions and fewer roots. Relative to $H$ its mass falls by at most $4^{t-s}$, since each $J_i/A_i<4$. Its binade is at least $k-2(t-s)$, so its inductive population bound is at most $2^{N-k-t}$. The $2^t$ terms fit the target. Hence in a potential violation **every** relaxed prefix missing at least one root lies below $K$, even when several roots are missing simultaneously.

**All roots present.** The deletion and link estimates in [the one-root proof](four-relaxed-prefix.md) apply to a single component with the common product of all other components left intact. For clarity, deleting an ordinary vertex with $d$ ordinary neighbors and $b\in\{0,1\}$ adjacent children uses $N-1$ positions. Its unshifted selected link uses $N-1-d-b$. When $b=1$, the affected root and surviving child are represented by the ordinary two-alternative clique touching the other private site as in the one-root proof. If $b=0$, the link has fewer ordinary vertices. Projecting the deletion choices away from these neighbors preserves prerequisites, since no root is removed. The deletion-to-link mass ratio is at most $2^{d+b}$. If the deletion reaches $K$, each branch therefore costs at most $2^{N-1-k}$.

Forbidding a child replaces its component by an ordinary two-alternative clique, leaving $N-1$ positions. In its selected branch that child and its root supply a dyadic shift; the other child is an ordinary optional vertex. If the forbidden child's distinguished interval exists put $\delta=1$, otherwise $\delta=0$. The unshifted selected branch has $N-2-\delta$ positions. The deletion-to-link ratio is at most $2^{1+\delta}$, exactly as in the one-root proof because the spectator product cancels. Applying induction again proves that the deletion must be below $K$. With the roots available, further deletions of ordinary or child positions only decrease mass. This establishes proper-prefix essentiality for every availability set.

**The finite proof.** The underlying ordinary interval graph is a disjoint union. All zero decomposition, anchor, and rank inequalities are those of the [star proof](../star/proof.md). Containment absorption can be performed on each ordinary side as in the one-root proof; every individual relaxed conditional choice retains its mass. Each child touches at most one ordinary anchor, and every root has raw weight at least two and touches no anchor. Conditional numerator and denominator bounds allow all subsets and still hold. Projecting between relaxed prefixes proves the same partial suffix product inequalities, including at steps when introducing a root lowers the partial mass. At the last step choices which omit the last positive contribute at most the relaxed preceding mass, and choices selecting it project into that preceding family with all its free anchors unavailable. This suffices for the original one-sided lattice bound. These arguments are independent of how many roots come before or after a particular child.

There are still 27 light traces after the scalar stage. A root changes the ordinary semantics on a light prefix only if it and at least one of its own children are light. A possible active placement consists of one root position with raw weight at least two and zero new anchors, together with one or two distinct other positions with at most one new anchor each. Among the 27 traces there are 20 such placements in total. **No trace admits two disjoint placements.** The checker enumerates pairs of placement masks and explicitly tests disjointness. Thus even with arbitrarily many actual roots a particular light trace needs only the ordinary exact check or one of the 20 already checked marked sums. A light child with a heavy root is free apart from its ordinary conflicts at every light prefix; a root with no light child is an ordinary selectable position there. Heavy continuations use the proved relaxed suffix and seed bounds. This completes the induction.

## Passing from reduced factors to arbitrary one-site chains

Here is the substitution argument needed for the physical statement. A chain of length $L$ with $d$ chronological doublings has normalized mass $B=n/2^d$ and cost $f=L-d$. A dyadic shift $2^\alpha$ of a represented mass shifts its binade by $\alpha$ and leaves its population unchanged.

Induct on the number of *physical* one-site factors, allowing an arbitrary further product of reduced factors and an arbitrary disjoint ordinary graph at every induction level. With no physical factors the preceding theorem applies. Freeze all but one physical factor, denoting the mass and cost of everything frozen by $Z,b$. For every ordinary interval graph $H$ the inductive bound on $ZP(H)$ now reads $2^{b+|H|-\lambda(ZP(H))}$. For every reduced factor $F_i$, $ZF_i$ is likewise covered at its indicated cost, because one less physical factor remains.

Replay the one-site reduction for the active physical chain with the following substitutions: multiply every branch mass by $Z$, and wherever the ordinary graph of noncrossing intervals is $H$, put $g=\lambda(ZP(H))$, $K=2^g$, $U=2^{b+|H|-g}$. This is a new use of the argument, rather than the numerical inequality for $B$ alone. The steps requiring verification are as follows.

1. Each interval link $H'$ or amended interval graph used to bound a branch is ordinary. With $a$ vertices removed, $ZP(H')\ge 2^{-a}ZP(H)$ as before. At least seven crossings are covered by the same crossing count, branch count and mass ratio. Three crossings give a same-endpoint star rewrite. Any same-length star rewrite gives an ordinary graph after the appropriate dyadic shift. If its number of chronological doublings changes from $d$ to $d'$, its construction bound is still $2^{b+L-\lambda(Zn)}$.
2. In the [six-crossing proof](six-crossings.md), the two initial branches still sum to $ZP(H)\,a_t/a_{t-1}$; the rest of the proof compares this mass, proper-link masses and added-interval masses in units of $K$. The deletion ratio, equal-weight shifts, and all local physical ratios $a_j/a_{t-1}$ are unchanged. At five crossings the empty choice and the nested-pair representation are exact interval identities. The last-bypassed-vertex exchange changes only the active chain, taking it to star or six crossings. The four-crossing case with just one later top use reduces to star or five. The order of these applications is acyclic.
3. For the repeated top at four crossings, section 5 of [the five-crossing note](five-crossings.md) expands actual prefix values and bounds their induced interval graphs. The $m$-bypass bound still has coefficient $(2m+3)/2^m$ relative to the new $U$. The actual-doubling deduction uses the same prefix ratios and full-cost links: failed caps force a deletion ratio $>(3/4)2^c$, in which $Z$ cancels. It still forces $P,P+u,2P$ and the optional single early addition. The same ratio on the right gives the [right-side normal form](four-right-normal.md). Its exchanges preserve the endpoint and cost. The zero-doubling-between-uses case has a same-length star rewrite. Alternatively the [separation inequality](four-crossing-separation.md) uses ratios and caps alone. None of the optional projected-endpoint or explicit digit-population shortcuts are required for this reduction.
4. At $q=1$ after the right rewrite, the first later crossing supplies the empty choice and gives an ordinary interval graph. Otherwise the [two-port factorization](four-boundary-transfer.md) represents the active chain by precisely one of the reduced factors already proved, with its exact dyadic normalization and cost. All spectators still multiply that factor. This closes the physical induction.

In particular a chain formed by using $a_i$ as the only initial input of the next chain block computes a product of its scalar block endpoints, and the lengths add. The result does not assume that each numerical factor is optimally built.

## A common crossing at the final addition

There is also a sufficient test when a final addition reaches back past both sites of a serial construction. Let $x$ be its current endpoint and $y$ a positive earlier entry. Every prefix has the serial form, so it has its own construction bound. The small-step count along the actual construction never decreases. Thus both $\nu(x)$ and $\nu(y)$ are at most $2^{L_x-\lambda(x)}$, where $L_x$ is the length to $x$. If $x+y$ remains in the binade of $x$, subadditivity suffices. If it enters the next binade, carries must pass from the column $\lambda(y)$ through $\lambda(x)$ inclusive. Hence $\nu(y)\le\lambda(x)-\lambda(y)+1$ also suffices. This includes a final reference to any earlier power of two. For example append $2210=2209+1$ to the displayed two-hole construction. The jump to 1 crosses both sites.

The [checker](census_series.py) repeats the original exact tests, verifies the active-role exclusion, exercises simultaneous root deletion on small dyadic models, and generates 729 labelled products of two four-crossing cores. The theorem does not cover an arbitrary overlapping pair of missing sites with no single-input cut.

For an exhaustive control, the same checker enumerates all live parent-labelled graphs with exactly two missing sites at lengths seven and eight. The first three classification columns partition each row. “Neither” means there is no single jump across both sites and no cut of the requisite single-input kind. Some or all of those graphs can be handled by other arguments.

| Length | Single-input cut | Common crossing | Neither | Total |
|---:|---:|---:|---:|---:|
| 7 | 0 | 578 | 25 | 603 |
| 8 | 1 | 8,436 | 486 | 8,923 |
