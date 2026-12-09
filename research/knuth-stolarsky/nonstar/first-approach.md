# Approaching the first forced doubling

The [first-crossing reduction](first-crossings.md) leaves the entries $p,z=p+v,2p$ and two later uses of $z$. There are no other edges entering the later chain from before $2p$. This note uses that reduction to restrict the *approach* to $p$. It concerns a least failing endpoint among all parent-labelled constructions with at most two nonstar steps. Thus it may use the construction bound at strictly smaller endpoints of the same class. This extra induction hypothesis matters.

Let $C$ be the endpoint coefficient of $2p$ and let $D=c_1+c_2$ be the sum of the coefficients of the two injections of $z$. These coefficients refer to separate parent occurrences. The endpoint is $n=2pC+(p+v)D$. In the hard four-crossing case the preceding proof gives $(p+v)D<K_0$, $pC>3K_0/2$, and, with $b$ the index distance from $v$ to $p$,
$$
           D/C<2/3,\qquad p/v>(3/4)2^b,\qquad p>3v .
$$
Every step from the second after $v$ through $p$ consequently doubles. If the first also doubles, $p=2^b v$. Otherwise the first is star, since it precedes the first hole. Write it $v+y$ with $y<v$ and put $\alpha=b-1\ge1$. Then $p=2^\alpha(v+y)$ and $v<2y$ by the strict growth inequality. If the distance from $y$ to $v$ is $a$, the given star prefix writes $v=y+d_1+\cdots+d_a$, all $d_s$ earlier than $y$, since the total increment is less than $y$.

**Claim.** In the latter alternative a least failing construction must have $a=1$. Put $j=\operatorname{index}(y)$, $G=2^\alpha(2C+D)$, $W=G+D$, and let $H$ be the number of steps after $v+y$. Then
$$
 n=yG+vW=y(G+W)+\sum_s d_s W,\qquad L=j+a+1+H.
$$
There is a construction of $W$ in $H$ steps and of $G+W$ in $H+1$. For $W$, use $v=1,y=0$ so that $v+y=1$ is already available. For $G+W$, start with $v=y=1$, then make $2$. In both cases replay from $v+y$ onwards: the only needed inputs from before it are $v$ to form $p+v$, then the two designated uses of $z$. The gate $2p$ increases past $p+v$ since $\alpha\ge1$, and can omit its predecessor. At the second hole the projected boundary still has $P=2^e(w+u)>u$, since $w$ is at or after the first hole. All other gates are star. Each multiplication by these factors after a star prefix therefore uses at most two nonstar steps. The separate positive summands are strictly smaller than $n$, so their construction bounds hold by leastness. This is where the use of leastness enters.

As $v<2y$ and $G>0$, we have $n<2y(G+W)$ and $n<3yW$. The construction for the first summand has length at most $L-a$. For an increment at index $l<j$, the corresponding length is $l+H=L-a-1-(j-l)$, and $y\le2^{j-l}d_s$. Thus each of the $a+1$ populations is at most $2^{1-a}$ times the original allowance. Their sum fits for $a\ge3$. When $a=2$ and the increments coincide, they give one shifted summand and the two halves fit.

For two unequal increments set $d=d_1+d_2$, let the larger occur at index $j-\delta$, and put $B=2^{L-\lambda(n)}$. The smaller is available then. Add it to the larger and append the scalar program for $W$. This gives $dW$ in at most $L-\delta-2$ steps. If $2^{\delta+1}dW\ge2^{\lambda(n)}$, its population is at most $B/2$, as is that of $y(G+W)$. Otherwise
$$
 (2^{\delta+1}-1)d<y(1+G/W)<2y,\qquad d/y<2/3 .
$$

For this final alternative use the two injections separately, following the [two-injection calculation](two-injections.md) with the actual first-cut coefficients. Let $s$ count internal gates after $2p$, omitting the two injections; $L=j+\alpha+s+7$. If $H_i$ internal gates have a zero parent in the projection for $c_i$, the [first-cut proof](first-crossings.md) constructs $c_i$ in $s-H_i$ steps with at most the last hole, and $C\le2^{H_i}c_i$. It constructs $C$ in $s$ steps. Thus for $x=y,d_1,d_2$, every product of $x$ by $C,c_1,c_2$ costs at most $M=2^{j+s-\lambda(yC)}$ in population, by chronological growth, a star prefix and the one-site bound. Expand
$$
 n=2^\alpha(2y+d)(2C+c_1+c_2)+(y+d)(c_1+c_2).
$$
Each of $y,d_1,d_2$ has five shifted contributions, giving $15M$. With $\rho=D/C<2/3$ and $d/y<2/3$,
$$
 \frac{n}{2^{\alpha+1}yC}
 =(2+d/y)(1+\rho/2)+2^{-\alpha-1}(1+d/y)\rho
 <(8/3)(4/3)+(1/4)(5/3)(2/3)=23/6<4 .
$$
Therefore $\lambda(n)\le\lambda(yC)+\alpha+3$, so $B\ge16M$. This settles the last alternative with $a=2$.

In a least failing construction the first fork is consequently approached either by pure doublings from $v$, or from consecutive $y,v=y+d$ followed by $v+y$ and doublings to $p$. The chain can still have an arbitrary star prefix through $y$. This argument transfers a left-boundary reduction to the first site; the two-site projections justify the induction, and the marked coefficients control the still-present second site.
