# Three successive Fibonacci additions at the one-addition boundary

For the [normalized two-nonstar construction](one-side-growth.md) with $h=1$, the construction bound holds if the pair $(w,t)$ is reached by **three successive Fibonacci updates**. Precisely, let $x>y$ be entries of the original prefix, with $x$ at index $j$, and suppose the next three entries are
$$
             x+y,\qquad 2x+y=t,\qquad 3x+2y=w
$$
with the indicated chronological parents. The prefix up to $x$ and the suffix beyond $w$ have arbitrary lengths. The hypotheses include the earlier one-nonstar construction result. In conjunction with the [descent for two or more doublings](descent.md), these same three updates suffice at all normalized $h\ge1$.

Write $D=e+h+m+2,\ K=2^{\lambda(n)-D},\ T=2^{\lambda(xQ)},\ M=2^{j+g}/T$, using $Q,F,g$ from the normalized suffix. If $k$ additions separate $x$ and $w$, the original budget is $16\,2^k(T/K)M$. For $d=j-\operatorname{index}(y)$, chronological growth gives $x\le2^d y$. Consequently each of $xQ,xF,yQ,yF$ has population at most $M$: a possible one-binade drop from $Q$ to $F$ is paid for by a saved addition in its star chain. More precisely, if $yQ\ge T$, the bound on the last two products is $2^{-d}M$.

For $h=1$ the exact expansion is
$$
 n=2^{e+m}5UQ+2^eUF+2^m uQ+uF,\qquad U=2w+t,\ u=w+t.
$$
Also $K\le n/2^D\le(22U+3u)Q/32$, by $e,m\ge1$ and $F\le Q$. These same estimates apply to every suffix of the specified type.

First suppose there are **four** successive updates starting at $x,y$, so that $t=3x+2y,w=5x+3y$. Then $U=13x+8y,u=8x+5y$. Expanding the four contributions in binary costs at most
$$
 [\nu(65)+\nu(40)+\nu(13)+\nu(8)+2\nu(8)+2\nu(5)]M=14M.
$$
Since $y<x$, the size estimate gives $K<501 xQ/32 <32T$, hence $K\le16T$. As $k=4$, the available budget is at least $16M$.

For **three** updates we have $U=8x+5y, u=5x+3y$. The $x$ coefficients in the four contributions are $40,8,5,5$, of total binary population seven. The $y$ coefficients are $25,5,3,3$, of total population nine. The budget is at least $16M$ if $K\le8T$, proving that case directly. Otherwise $K=16T$ because, writing $\alpha=xQ/T,\beta=yQ/T$,
$$
           32K/T\le191\alpha+119\beta <620.
$$
This implies $\beta>1$, since otherwise the right side is less than $2\cdot191+119=501$. It also implies $\alpha>512/310>8/5$ since $\beta<\alpha$. Thus $\lambda(5xQ)\ge\lambda(xQ)+3$. Constructing 5 by $1,2,4,5$ and appending the star construction for $Q$, or its shorter counterpart when $F<Q$, gives population at most $M$ for both $5xQ$ and $5xF$. Since $40=8\cdot5$, the four $x$ terms now cost only $4M$. If $d\ge2$, each $yQ,yF$ costs at most $M/4$. Thus the total is at most $(4+9/4)M<8M$, the available budget.

It remains that $d=1$. If $x=y+z$ for its labelled parent $z<y$, the same prefix has four updates starting at $y,z$, just considered. If $x=2y$, the entire suffix from $y$ is a scaled one-site construction, so the [serial result](census-series-proof.md) applies. Finally suppose the labelled gate at $x$ omits $y$, so this is the first missing predecessor. Write $x=p+a$, $a\le p<y<x\le2p$. The original prefix from $p$ through $y$ is star, with total increment $y-p<p$, so all its increments are operands through $p$. Its only later use beyond $p$ is $y$ in $x+y$. Delete the block, calculate $x=p+a$ as a star addition, and compute $x+y$ by adding $p$ and the deleted increments. This uses the original number of gates and retains both $x$ and $x+y$. Every later gate is unchanged; only the second missing predecessor can remain.

The [integer checker](suffix_fibonacci.py) verifies the expansions, estimates and binade split on labelled examples and on integer scalar relaxations.
