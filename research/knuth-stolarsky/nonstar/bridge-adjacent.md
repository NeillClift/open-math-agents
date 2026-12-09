# Two consecutive nonstar steps

**Theorem.** Fix a live, parent-labelled, strictly increasing addition chain from 1 to $n$ with $L$ additions. Suppose its only two nonstar steps are consecutive, at $t,t+1$. Then
$$
                         \nu(n)\le 2^{L-\lambda(n)}.
$$
The proof uses the [one-nonstar-step construction theorem](one-nonstar-step.md), which is a computer-assisted research result awaiting independent review. There is no assumption on the cut width or the number of old values reused in the suffix.

Write $X=a_t$, $Y=a_{t+1}$. We have $X<Y<2X$, since $Y$ uses only operands strictly earlier than $X$. Suppress the contribution of the single gate $X$, leaving every other earlier value unchanged. At every gate write the resulting decomposition as $a_i=e_i+Xc_i$. Initially $e_i=a_i,c_i=0$ for $i<t$, $(e_t,c_t)=(0,1)$, and $(e_{t+1},c_{t+1})=(Y,0)$. Thereafter both coordinates add by the original labelled parents. Put $E=e_L,\ C=c_L$, so $n=E+XC$.

### Paths avoiding $X$

Let $h$ count the suffix steps that use $X$ as their older operand. It is positive by liveness. Omitting gate $t$ leaves the old increasing prefix through $a_{t-1}$, followed by $Y$ itself, whose parents survived. Hence this prefix has at most one missing predecessor and remains strictly increasing. Starting at $Y$ every suffix gate uses the preceding value. Each of the $h$ additions of $X$ becomes an identity in the $e$-coordinate. Removing these identities leaves strictly increasing star steps, so $E$ has a construction of length at most $L-1-h$ with at most one missing predecessor. In particular the possible drop to zero in the formal value assigned to the removed gate is never an entry of this constructed chain.

We have $XC\le hE$. Starting after $Y$, a suffix addition that does not use $X$ preserves the largest ratio $Xc_i/e_i$ of its two inputs by weighted averaging. Older, unaffected inputs have ratio zero. An addition of $X$ increases the ratio by $X/e_{i-1}<1$, since $e_{i-1}\ge Y>X$. Induction gives the assertion. Thus $n\le(h+1)E\le2^h E$ and $\lambda(E)\ge\lambda(n)-h$. The one-site theorem bounds
$$
                         \nu(E)\le2^{L-1-\lambda(n)}.
$$

### Paths through $X$

Let $p$ be the larger parent index at $t$. Truncate the original star prefix at $p$ and append $X$ using its original parents. Since $p\le t-2$, its star construction saves at least two additions relative to the original prefix through $Y$.

Write $r$ for the first use of $X$ after $Y$, $a$ for the number of suffix gates strictly between $Y$ and $r$, and $z$ for the number of gates *after* $r$ whose older operand has zero $c$-coordinate. Until $r$ all suffix coefficients are zero. At $r$ the coefficient becomes 1. From then on the coefficients are positive and nondecreasing; removing a gate counted by $z$ simply removes an identity. Every remaining addition uses the preceding coefficient and an earlier positive coefficient, including the available 1 when $X$ is used again. Scaling this chain by $X$ and appending it to the star construction through $X$ proves
$$
                       L_{XC}\le L-3-a-z .
$$
Here the further savings consist of the $a$ zero gates, the first unit at $r$, and the $z$ later identities.

Before $r$, every $e$-coordinate is at most twice the preceding running maximum; it starts at $Y$, which dominates the earlier surviving values. At $r$ we therefore have $c_r=1,\ e_r\le2^aY$. For later comparisons use $e_i/c_i$ on positive coefficients and include the exceptional earlier operand $X$ with ratio zero. Adding two positive coefficients preserves the largest ratio seen so far. When the older operand has zero coefficient, its $e$-value is at most that of the current predecessor: every pre-$Y$ value is at most $Y$, and the suffix $e$'s are nondecreasing from $Y$. Such a gate can at most double the running ratio bound. Thus
$$
                E/C\le 2^{a+z}Y,\qquad
                n/(XC)\le 1+2^{a+z}Y/X<2^{a+z+2}.
$$
It follows that $\lambda(XC)\ge\lambda(n)-a-z-2$. The star-chain construction bound gives $\nu(XC)\le2^{L-1-\lambda(n)}$. Adding the two population bounds proves the theorem.

For example $1,2,3,4,8,11,14,19,28,47,66$, with $19=11+8,\ 28=14+14,\ 47=28+19,\ 66=47+19$, splits as $66=28+38$. Here $X=19,\ Y=28,\ h=2,\ a=z=0$. The $XC$ construction is $1,2,3,4,8,11,19,38$ with $4=3+1$; the older doubling $28=14+14$ becomes chronological in the $E$ construction. In particular this example, which resisted the simple halving and same-value rewrites in the [exchange note](bridge-exchange.md), is covered.

The [checker](bridge_exchange.py) reconstructs the two chains, verifies their saved additions, checks both path ratios and tests the integer binades. It passed all 86,404 live, parent-labelled chains of length nine with consecutive nonstar steps, including all 2,732 chains with four crossings at each site and two shared occurrences. At lengths seven and eight the adjacent counts were 486 and 6,441. These are finite controls for the argument, not a bound on lengths.

## What the last nonstar step of a least counterexample would require

Suppose $n$ is the least positive integer violating ordinary KS and fix any shortest parent-labelled chain to $n$ that has a nonstar step. Let its last nonstar step be at $s$, put $X=a_{s-1},Y=a_s$, and retain the meanings of $h,r,a,z$ above. There is no restriction on the preceding number of holes. Then

$$
               \ell(X)=s-1,\qquad z\le1,\qquad
               Y>(2-2^{-(a+z)})X .
$$

The chain is live by shortestness. Deleting $X$ again gives $E$ in $L-1-h$ additions; its original prefix through $a_{s-2}$ is preserved, $Y$ is larger than that prefix, and the suffix is increasing after identities are removed. This time we use the least-target hypothesis for $E<n$. It gives the same half-budget bound on $\nu(E)$. If $X$ had a construction of length at most $s-2$, substitute that construction in front of the scaled star coefficient sequence. The previous proof of the half-budget bound on $XC<n$ then applies using ordinary KS at that target. Consequently $X$ has to be reached optimally in the given chain.

With the original prefix through $X$ the length bound on $XC$ is now $L-2-a-z$, one addition weaker. Thus if $n\le2^{1+a+z}XC$, the two half-budget inequalities still close the target. A least counterexample must have $n>2^{1+a+z}XC$. The ratio bound can be tightened at these spacings. After $r$, every zero-coefficient older operand comes from strictly before $r$, and its residual value is at most $2^aY$. Its addition increases the ratio $e_i/c_i$ by at most $2^aY$, since $c_i\ge1$. Positive/positive additions take weighted averages as before. Hence
$$
              n/(XC)\le 1+(z+1)2^aY/X<1+(z+1)2^{a+1}.
$$
For $z\ge2$ the latter is at most $2^{1+a+z}$, a contradiction. For $z=0,1$ we have $1+z=2^z$. Combining the strict lower bound and the displayed upper bound gives the claimed lower bound on $Y/X$. For $a=z=0$ it only recovers $Y>X$. No computer-assisted theorem is used in this necessary condition when a least ordinary counterexample with a nonstar step is hypothesized.
