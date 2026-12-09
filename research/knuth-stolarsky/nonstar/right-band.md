# Separate bounds on the two doubling runs in the last band

This is a new deduction for the normalized, live, parent-labelled two-nonstar construction in [two-live-values.md](two-live-values.md). It uses the earlier one-nonstar construction result with its stated computer-assisted dependencies. No shortest-chain or fixed-prefix replacement hypothesis enters the estimates. The open case has one doubling after the final hole, denoted by `h=1`.

Let the prefix reach $w$ at index $i$ and take $u=w+t$, $U=w+u$, $P=2^eU$, $S=P+u$, $T=4P+S$, $X=2^mT$ and $V=X+S$, where $e,m\ge1$. The terminal $g$ star gates may first return to $X$ by forming $V+X$. After that only $V$ or newer values are used. Write $n=FV+HX=XQ+SF$ with $Q=F+H$, and put $\epsilon=1$ for a return and $0$ otherwise. The tail supplies a star program for $Q$ in $g$ gates and one for $F$ in $g-\epsilon$ gates by contraction. Set

$$
k=\lambda(n)-e-m-3,\quad K=2^k,\quad Y=2^{i+g}/K,\qquad
x=UQ/K,\quad y=uQ/K,\quad f=F/Q,\quad a=2^{-e},\quad b=2^{-m}f .
$$

Here $\lambda(v)=\lfloor\log_2 v\rfloor$. The target allowance is $16Y$. From the previous reduction we only need to consider $3/2<x<8/5$, $x/2<y<1$ and $1/2\le f\le1$. The four shifted products in the exact expansion

$$
n=2^{e+m}(5UQ)+2^eUF+2^m uQ+uF
$$

have population caps $8Y,4Y,4Y,4Y$. For example $5UQ>4K$, and $5$ is built in three steps after $U$, whose index is $i+2$. The cap for $UF$ uses $UQ>K$. The caps for $uQ,uF$ use $uQ>K/2$ and the index $i+1$ of $u$. In each instance a one-binade drop from $Q$ to $F$ is covered by the saved terminal gate. All product programs use at most the first missing predecessor.

## Four sufficient inequalities

Any one of these inequalities proves the construction bound:

| Term being grouped | Sufficient comparison | Population at that comparison |
|---|---|---|
| $A=2^e U(5\cdot2^m Q+F)$ | $(5+b)x\ge8$ | $8Y$ |
| $B=u(2^mQ+F)$ | $(1+b)y\ge1$ | $4Y$ |
| $C=2^m TQ$ | $5x+ay\ge8$ | $8Y$ |
| $D=SF$ | $(x+ay)f\ge2^{1-\epsilon}$ | $4Y$ |

We have $n=A+B=C+D$. For $A$, make $5$ in three steps, double $m$ times to $X'=5\cdot2^m$, add one to get $V'=X'+1$, then replay the $g$ terminal gates on $V',X'$. The result is $5\cdot2^mQ+F$. Appending this program to the prefix through $U$ gives length $i+m+6+g$ before the irrelevant final shift. The comparison in the table puts the unshifted product at or above $2^{m+3}K$, giving $8Y$. For $B$, start the scalar program at $1$ and take $X'=2^m$, $V'=X'+1$ instead. Length $i+m+2+g$ and threshold $2^m K$ give $4Y$. In each case the unchanged pair of terms in the complementary group costs at most $8Y$ for $B$ or $12Y$ for $A$, as needed.

For $C$, after $P$ form $2P,4P,5P,5P+u=T$ by four star steps. Its product with $Q$ takes at most $i+e+6+g$ gates, and the comparison puts $TQ$ at or above $2^{e+3}K$. For $D$, the actual prefix through $S$ has length $i+e+3$, and the multiplier $F$ takes $g-\epsilon$ more steps. The comparison is exactly $SF\ge 2^{e+1-\epsilon}K$, giving $4Y$. Their complementary sums have the same separate caps $8Y$ and $12Y$. The $C$ comparison is the earlier same-binade deletion in [one-side-growth.md](one-side-growth.md). The $D$ comparison for a return improves $UF\ge K$ by retaining the positive term $uF$.

The exact mass relation is $8\le(5+b)x+a(1+b)y$. If the first two comparisons miss,

$$
  \max\left(\tfrac32,\frac{8-a}{5+b}\right)<x<
  \min\left(\tfrac85,\frac8{5+b}\right),\qquad y<\frac1{1+b}.
$$

In particular $m=1$ forces $x<32/21$ because $f\ge1/2$. All four sufficient comparisons include equality.

## Carries bound both run lengths

Write $N=2^{\lambda(n)}$. If none of the comparisons applies then $A<N$, $B<2^mK$, $C<N$ and $D<2^{e+1-\epsilon}K$. In adding positive $A,B$ to reach $n\ge N$, each binary position above the leading bit of $B$ up to the new top bit needs an incoming carry. More precisely, a carry into position $\lambda(n)$ must propagate from the addition at each position $j$ with $\lambda(B)\le j<\lambda(n)$, since $B$ has zero bits above $\lambda(B)$ and $A<N$. Every carry decreases the summed input population by one. Thus

$$
 \nu(n)\le\nu(A)+\nu(B)-[\lambda(n)-\lambda(B)]
          \le20Y-(e+4).
$$

For the second split the same proof yields $\nu(n)\le20Y-(m+3+\epsilon)$. The two carry counts bound the same deficit and can be compared by taking their maximum. Hence every still unresolved chain must satisfy **both**

$$
               e+4<4Y,\qquad m+3+\epsilon<4Y .
$$

This confines each exponent separately. The earlier test in [gemini-review.md](gemini-review.md) used $\min(e,m)+2$ carries from adding all three lower terms to $2^{e+m}5UQ$. The exact computable cuts here can be stronger than the exponent-only inequalities by retaining the actual $\lambda(B),\lambda(D)$. If $\epsilon=1$ and $uF\ge K/2$, the contracted $F$ program at $u$ improves its individual cap from $4Y$ to $2Y$. Then the same reasoning replaces the threshold $4Y$ in both inequalities by $2Y$.

## How much a surviving return can reuse its older input

At a return the fourth comparison forces $(x+ay)f<1$. As $y>x/2$ and $x>3/2$, this gives

$$
              f<\frac{2}{3(1+2^{-e-1})}.
$$

For $e=1$ the upper endpoint is $8/15$. To interpret this, set $J=2F-Q=F-H$. Project $V$ to 1 and $V+X$ to 0, then replay the later gates. The resulting number is $J$, as can be seen by writing $n=H(V+X)+JV$. Thus $J=0$ precisely when no later gate reuses $V$ (all those gates use their predecessors). In that event remove $V$ and its return by doubling $X$ and adding $S$: $V+X=2X+S$. This is a no-return representative with $m$ increased by one, $g$ decreased by one, and unchanged total length.

When $e=1$ and $V$ is reused, $F/Q<8/15$ implies $F>8J$, so $F\ge9$, $Q=2F-J\ge17$, and $g\ge5$. In the projection from $V+X$ alone, the coefficient $H$ starts at 1. At a use of $V$, $H$ does not increase, and each other gate can at most double it. Therefore $H\le2^{g-2}$. At $g=5$ the strict inequality $H>7J$ forces $(J,H,F,Q)=(1,8,9,17)$. This coefficient pair is attainable by doubling $V+X$ three times, then adding $V$. Attainability of the pair makes no assertion about a KS counterexample.

## A short middle run permits at most two later uses of $V$

For $m=1,2$ every return with at least three **subsequent** references to $V$ satisfies the construction bound, for arbitrary $e$, prefix and terminal lengths. The initial gate $W=V+X$ is excluded from this count. The same conclusion holds at $(e,m)=(4,3)$.

Let $d$ count the later references and $s=g-1-d$ the remaining ordinary gates after $W$. Write $L_0=L-g$ for the original length to $V$. In any still outstanding return the fourth comparison gives $F/Q<2/3$, so $J=F-H<H$. Project independently from $W$ and from each of the $d$ references to $V$. Then

$$
 n=HW+V\sum_{j=1}^d z_j,\qquad \sum_{j=1}^d z_j=J .
$$

To construct $H$, start at 1 at $W$, copy the running value at each reference to $V$ and carry out the $s$ ordinary gates. To construct $z_j$, put a 1 at reference $j$, start with all earlier projections zero, and copy the predecessor at all other references. If $c_j$ ordinary gates have a zero parent (including both-zero gates), the positive projections form a star chain in $s-c_j$ additions after copies and zeros are contracted. All ordinary older operands are at or after $W$. Also $H\le 2^{c_j}z_j$. Indeed after $c'$ counted gates, the $H$ projection at each vertex is at most $2^{c'}\max(1,z')$ for its marked projection $z'$. At ordinary positive gates this propagates by addition; a zero parent costs at most a factor of two. The $H$ projection is copied at every reference, including the marked one's birth. This proves the inequality since $z_j>0$ by the chronological suffix.

For $m=1,2$, $V$ itself has a construction of length $L_0$ with at most the first hole. Independently $W=2^{m+1}T+S$ has such a construction in $L_0+1$ gates. Indeed the no-return endpoint is available at its original length with a star repair after $P$ for each exponent $1,2$ ([four-right-normal.md](four-right-normal.md)) and exponent $3=h+2$ ([exceptional-step.md](exceptional-step.md)). Each construction can append its own projected star chain. Thus $HW$ costs at most $L-d$ gates and $Vz_j$ at most $L-1-d-c_j$. Since $J<H$ and $V<W<2V$, we have $n<2HW$ and $n<3HV\le 3\cdot2^{c_j}Vz_j$. The respective binade losses are at most one and $c_j+2$. The one-hole result bounds **each** of the $d+1$ populations by $2^{1-d}$ times the original allowance. Their sum fits when $d\ge3$, including equality at $d=3$.

At $(e,m)=(4,3)$ the no-return exponent for $V$ is 3 as above. For $HW$, use instead the physical no-return chain to $W$ with exponent $m+1=4=e$ followed by the star program for $H$; the [equal-run no-return theorem](gemini-review.md) gives the construction bound at its length $L-d$. This suffices for the identical population estimate. In all three cases, when $d=2$ the same proof also works if $VJ\le SH$: then $n=H(2V-S)+VJ\le2HV$, reducing both marked binade losses to at most $c_j+1$, and the budget fractions are $1/2,1/4,1/4$.

For a *least ordinary KS counterexample*, the exclusion with $d\ge3$ holds at any $m$ if a shortest chain has this normalized suffix and $J<H$. The original constructions to $V$ and $W$ already have length $L_0$ and $L_0+1$; append the projected programs. All these positive summands are strictly smaller than $n$, so leastness bounds their populations at the stated lengths. The same observation applies to a least failure in the entire class of at-most-two-hole constructions because these projections also stay in that class. This use of leastness does not settle an arbitrary fixed representative at general $m$.

## Controls and limitations

The [standalone exact replay](right_band.py) builds four grouped programs, checks the two forced carry counts, and exhausts both types of labelled terminal suffix through six gates for the specified small controls. A fixed live prefix is $1,2,3,4,7$, with $4=2+2$, $7=4+3$ and $t=4$. Take $e=2$ in the following examples. With no return, use five older-operand indices $0,0,0,2,3$ counted from $V$, so $F=Q=11$. At $m=3$, $B$ passes and each of the other grouped comparisons misses. At $m=5$ all four miss, with $n=131505$, $K=128$. With a return, add $V+X$ and use the indices $0,1,0,3$, so $(F,Q)=(7,11)$. At $m=4$, only the $D$ comparison passes: $UF=126<K$ but $SF=581>2^eK=512$. These controls distinguish the arithmetic tests. The earlier finite prefix census already covers their small prefixes, and the [shared middle interval proof](two-site-interface.md) covers the full band.
