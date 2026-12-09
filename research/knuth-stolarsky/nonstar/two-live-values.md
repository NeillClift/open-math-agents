# Two live values in the remaining Knuth–Stolarsky construction

**Two-site result, 8 December 2026.** The [shared middle interval proof](two-site-interface.md) now gives the construction inequality for every parent-labelled chain with at most two missing predecessors. It uses the project's earlier computer-assisted results, which await independent review. Unrestricted KS remains open.

**Research update, 8 December 2026.** In the normalized one-addition case $u=w+t$, the construction bound holds for every $h\ge2$, at arbitrary prefix and suffix lengths. Here $h$ counts the doublings *after* $2P$ and *before* the first reuse of $S=P+u$. The new descent is algebraic and uses the previous one-nonstar and serial research results, which in turn depend on computer-assisted arguments awaiting independent review. The general two-nonstar case and unrestricted KS remain open.

**Why the descent terminates.** At the first cut keep $(x,y)=(w,t)$. At later cuts record both $U=2w+t=Ax+By$ and $u=Cx+Ey$. When a cut moves, retain the two rows, including the number of additions needed to construct each column separately. If the population estimates miss, the segment between the new inputs must consist of one addition followed by doublings. A successful further move decreases the upper index of the pair and restores the same coefficient ratios and length estimates. This removes the accumulation of error that stopped the earlier iteration. The [full proof and replay](descent.md) give the column constructions, the exceptional first-step exchanges, the strict inequalities at the binade boundaries and the decreasing index.

**What survives.** With $Q$ the terminal multiplier and $K=2^{\lambda(n)-(e+h+m+2)}$, the remaining normalized cases require
$$
                  h=1,\qquad 3K/2<UQ<8K/5 .
$$
At $h=1$ the five shifted contributions combine to four:
$$
 n=2^{e+m}(5UQ)+2^eUF+2^m uQ+uF .
$$
This identity proves the upper cutoff using a three-addition chain for 5. A genuine return additionally requires $UF<K$. Equal runs $e=m$ with no return are covered by combining the middle terms. Three consecutive Fibonacci updates into the two boundary values are excluded for every suffix. See the [arithmetic of the remaining band](gemini-review.md) and [Fibonacci proof](suffix-fibonacci.md).

There is also a restriction at the *first* nonstar step. If it skips $b$ values after its larger parent, collapse those values to the parent and separately propagate their shared increments through **both** boundary values. The base and increments together cost at most $(b+2)2^{-b}$ times the allowance. This covers every $b\ge2$; the case $b=1$ has further tests for its two adjacent inputs. See the [labelled projections](suffix-layers.md) and [three-addition window lemma](crowded-window.md).

**A numerical matrix test for any two-input block.** Suppose a value $x$ has index $l$, $y<x$ is available earlier, and after $p$ more gates $w=ax+by,\ t=cx+dy$, using nonnegative integral coefficients. The prefix through $x$ has at most one missing predecessor. Put $M=2^{l+g-\lambda(xQ)}$. This bounds the populations of $xQ,xF,yQ,yF$: for the earlier $y$, its additional index saving offsets the binade difference by chronological growth. In the genuine return the shorter construction of $F$ offsets the possible binade loss relative to $Q$. The three shifted $U$ terms and two $u$ terms therefore have combined population at most
$$
 M\{3[\nu(2a+c)+\nu(2b+d)]+2[\nu(a+c)+\nu(b+d)]\}.
$$
Let $b_0=\lceil\log_2((22U+3u)/(16x))\rceil$. The earlier [suffix size estimate](prefix-census.md) gives $\lambda(n)\le e+h+m+1+\lambda(xQ)+b_0$. Since $L=l+p+e+h+m+6+g$, the allowance is at least $2^{p+5-b_0}M$. Comparing the two coefficients certifies every permitted suffix at once. Another test writes the *pair itself* as a positive sum of smaller pairs, and certifies their contributions at their actual binades. This settles the coprime family $(80x+17,40x+9)$ from its specified prefix even where separate binary estimates miss. [Proof, example and checker](matrix-transport.md)

Gemini's review contributed the explicit adjacent-input test, the short late-exception proof and a clarification of the ordering in the star manuscript. One proposed generalization needs a spine hypothesis. A labelled example shows exactly where its implication fails. [Review and exact controls](gemini-review.md)
