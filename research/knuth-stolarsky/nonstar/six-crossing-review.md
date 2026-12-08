# Independent check of the six-crossing argument

8 December 2026. This review assumes the weighted interval theorem for
arbitrary nonnegative integer vertex weights and a fixed live, strictly
increasing addition chain with one mandatory site $t$. Write
$p<t-1$ for the larger parent of $a_t$, and $m=t-1-p$.
There are two crossing arcs at $t$ and four later crossing arcs. Write
$H$ for the noncrossing graph; it is the disjoint union of its left and
right parts. Write $A=P(H)$, $g=\lambda(A)$, $a=A/2^g\in[1,2)$,
$U=2^{|H|-g}$, and $B=n/2^d$.

The coarse six-term estimate proves the claim up to
$\lambda(B)-g=2$. Since $B\le6A$, only difference three remains,
where the allowed population is $4U$. Combine the two exits at $t$.
The group has mass $M=Aa_t/a_{t-1}\in(A,2A)$, by the product
decomposition into left and right and the addends for $a_t$.
The bypassed $m$ steps are all unmarked, since
$a_p\le a_i<a_t\le2a_p$ there. Replace the prefix to $a_{t-1}$
by the prefix to $p$ followed directly by the star addition at $t$.
Its population bound, divided by $U$, is
$u_0=2^{1-m+g-\lambda(M)}\le1$. If the new addition doubles, its
absent interval is compensated by the unit shift in its mass.

For each of the four later arcs $i$, let $c_i$ count vertices
deleted from $H$, $P_i$ be the remaining mass, and $w_i$ its
own weight. Then $u_i=2^{-c_i+g-\lambda(P_i)}\le1$ and
$\mu_i=2^{-w_i}P_i/2^g$. The first inequality follows by deleting
one vertex reducing mass by at most half. A failure requires the five
budgets to sum to more than four, hence at most one can be below one.
A proper ($c_i>0$) link of unit budget has $\mu_i<1$. Every
proper link has $\mu_i<2$. Full links have $P_i=A$, and if two
have equal weight their combined mass is a shift of $A$, saving
one unit of budget. Otherwise $q$ full links have total normalized
mass at most $a\sum_{j=0}^{q-1}2^{-j}$.

If $M<2^{g+1}$, total normalized mass is strictly less than
$2+2\sum_{j=0}^{q-1}2^{-j}+(4-q)+\mathbf1_{q<4}$.
For $q=0,1,2,3,4$ these bounds are $7,8,8,7.5,5.75$.
Thus $M\ge2^{g+1}$. In that case $u_0\le1/2$ and all four
other budgets must be one. At least one link is full, because otherwise
all four have normalized mass less than one and $M/2^g<4$.

Every full link must land at $j=t-1$. Indeed any $j<t-1$ deletes
the side interval ending at $t-1$, since $t-1$ is an unmarked
star step. For $p\le j<t-1$, let $r_i$ be the number of right
deletions and $l_i\ge1$ be the left deletions. The exact left mass
ratio equals $a_j/a_{t-1}$, because deleting left arcs crossing
$j$ leaves precisely that earlier prefix and $(j,t-1]$ contains
no marked step. The right mass ratio is at least $2^{-r_i}$. It follows
$$
  P_i\ge A(a_j/a_{t-1})2^{-r_i}\ge M\,2^{-r_i-1}
  \ge2^{g-r_i},\qquad u_i\le2^{-l_i}.
$$
This includes $j=p$, with non-strict inequalities even when
$a_t=2a_p$. Such an arc contradicts unit budget. All references
into the bypassed block are therefore to $a_{t-1}$. If only one
such reference exists, telescope the bypass into that single use by
successively adding its already available side operands. This gives a
star realization of the same length.

Let $r=2,3,4$ be the number of top references. Right deletions grow
monotonically with their source index, and all top references have the
same destination $t-1$. Thus the earliest one is full and its weight
$w$ is minimal. For another top reference $i$, the pair's combined
mass is a shifted $P(H)+2^{-(w_i-w)}P_i$. This is the mass of
$H$ plus one interval $(t,i]$ of weight $w_i-w$; no left vertex
is a neighbour and precisely the original right deletions are neighbours.
If its unshifted mass is at least $2^{g+1}$, the theorem bounds the
pair by $U$ and the total by $4U$. Otherwise
$\mu_i<2^{-w}(2-a)$. The remaining $4-r$ references are proper
unit links. Consequently
$$
B/2^g < 2a+2^{-w}[a+(r-1)(2-a)]+4-r .
$$
For $r=2,3,4$ the upper bounds are respectively $2a+4$,
$a+5$ and $6$, each less than eight, contrary to
$\lambda(B)-g=3$. I find no gap in this one-site result.
