# Two side additions before the last missing predecessor

**Research proof candidate, 8 December 2026.** In the [two-site reduction](mass-last-site.md), let $d$ count the additions from $w$ to $u$. The case $d=2$ satisfies the construction bound $\nu(n)\le 2^{L-\lambda(n)}$. Here $L$ is the length of the given parent-labelled chain and $\lambda(x)=\lfloor\log_2 x\rfloor$. This includes the previously open pure-doubling branch $w=2^\delta a$ and the branch with an exceptional first step. The proof does not require either description of $w$. The earlier [one-site](one-nonstar-step.md) and [serial](census-series-proof.md) proof candidates, with their computer-assisted dependencies, are premises. The new estimate below is algebraic.

### The left side of the cut

Fix a live, strictly increasing chain from 1, with the parents specified and exactly two sites omitting the immediate predecessor. After the earlier reductions, the prefix through $w$ has at most one such site. At index $i$ it reaches $w$, then two star additions give $u=w+a+b$ using values $a,b$ strictly earlier than $w$. The next value is $u+w$, followed by $e$ doublings to $P=2^e(u+w)$, the saved value $S=P+u$, and the last missing-predecessor step $2P$. We have $P>3u$, hence $e\ge1$. After $2P$ there are exactly two further references to an entry earlier than $2P$. Both use $S$. Their receiving gates and every other subsequent gate use their immediate predecessors.

Equal side operands are already covered. For unequal operands let $a>b$, let $\delta$ be the index distance from $a$ to $w$, and put $z=a+b$. Write $r,s$ for the final multiplicities of $2P,S$. Thus $n=r(2P)+sS$. Put $B=2^e(2r+s)$ and $C=B+s$. Then $n=w(B+C)+zC$. The [combined side-sum estimate](d2-side-sum.md) settles $2^{\delta+1}zC\ge2^{\lambda(n)}$ using the serial theorem. Otherwise $2^{\delta+1}zC<n$, so

$$
    (2^{\delta+1}-1)z < w(1+B/C)<2w,
    \qquad R:=z/w<2/3 .
$$

Only this last, numerical consequence is needed. It is independent of the order in which $a,b$ were added.

### Why the right-side reduction still applies

The earlier [right-side lemma](four-right-normal.md) was stated with a star prefix. We give the transfer to a prefix that can contain the first missing predecessor. Use the notation of the [physical last-site calculation](mass-last-site.md). Write $p$ for the index of $P$, $\mathcal R$ for the set of ordinary right jump intervals, $c=|\mathcal R|$, and $A=I(\mathcal R)$ for their weighted independence sum (a selection of disjoint intervals of total weight $j$ contributes $2^{-j}$). Put $K=2^k$ with $k=\lambda(SA)$ and $U=2^{p+1+c-k}$. In the remaining binade the population budget is $2U$, $PA>3K/2$, and the grouped contribution from the two equal parents at the last site has population cap $U/2$. Here and below a cap bounds the population, which is invariant under the power-of-two normalizations in that calculation.

Each later use of $S$ has population cap at most $U$ by the physical prefix lemma. If the cap at the second use is at most $U/2$, the three contributions together cost at most $U/2+U+U/2=2U$. Otherwise its cap, a power of two, equals $U$. Write $\mathcal R_2$ for the right intervals whose lower endpoint is at or after the receiving gate of the second use, $A_2=I(\mathcal R_2)$ and $c_0=|\mathcal R\setminus\mathcal R_2|$. The actual physical prefix-and-suffix construction through $S$, at index $p+1$, gives the cap $2^{p+1+c-c_0-\lambda(SA_2)}$. Equality to $U$ forces $SA_2<2K/2^{c_0}$. As $SA>PA>3K/2$, we obtain

$$
                    A/A_2> (3/4)\,2^{c_0}.
$$

Consequently every deleted interval has weight zero and the deleted intervals are pairwise disjoint. Conditional on any independent choice from $\mathcal R_2$, a positive weight cuts the extension factor to at most $(3/4)2^{c_0}$, as does any intersecting pair. These are exactly the interval hypotheses in the right-side lemma. Its placement argument uses only gates at or after $2P$. Before the first use the chain doubles. Between the uses the only possible ordinary nondoubling comes immediately after the first use and adds its predecessor's predecessor. After the second use only the next gate can return below it.

For clarity, the [same-length replacements](four-right-normal.md) for consecutive uses keep the output of the second use and the output of the following gate if it returns. They use the original prefix through $P$, including $u$, and have only star gates to its right. They therefore leave at most the first missing predecessor. The same applies if a single ordinary nondoubling and no doubling separates the uses. If that ordinary nondoubling is followed by a doubling, replace $Z,Z+S,(Z+S)+Z$ by $Z,2Z,2Z+S$. The discarded $Z+S$ has no other use by the interval placement argument. This replacement preserves the endpoint and length. Consequently the only form we need estimate is

$$
 Z=2^{h+1}P,\qquad T=Z+S,\qquad X=2^m T,\qquad V=X+S,\qquad m\ge1.
$$

The exponent $h$ counts doublings after $2P$ and before the first use in this form. If $h=0$, keep $P,S$ and replace the next two gates $2P,T$ by $S+P,(S+P)+P=T$. The remaining construction uses $T,S$ and newer values, so this also removes the last missing site. We may assume $h\ge1$. After $V$ an optional return has value $V+X$; every other older operand in the suffix is $V$ or newer.

### Counting the shifts

Let $g$ be the number of additions after $V$. Write $n=FV+HX$ by propagating coefficients through this suffix and put $Q=F+H$. With no return, $H=0$ and $Q=F$. With a return, the first two coefficient pairs, at $V$ and $V+X$, are $(1,0)$ and $(1,1)$. All later additions preserve $0\le H\le F$. Thus $F\le Q\le2F$.

Replacing both $V$ and $X$ by 1 builds $Q$ from 1 in $g$ star additions. If the return exists, replacing $V,X$ by 1,0 and contracting the first copy builds $F$ in at most $g-1$ star additions. All later operands have positive images, and contraction preserves the star property. For any $v\in\{w,a,b\}$ at index $j$, concatenate the physical prefix through $v$ with a scaled copy of one of these star constructions. This has at most one missing site. Since $w\le2^{i-j}v$ and $Q\le2F$, the [one-site bound](one-nonstar-step.md) gives

$$
   \nu(vQ),\ \nu(vF)\ \le\ M:=2^{i+g-\lambda(wQ)} .
$$

For $vF$ the possible one-binade loss is paid for by contracting the copy. In the no-return case $vF=vQ$ and there is no loss.

The multiplicities now have the explicit form $r=2^{h+m}Q$ and $s=2^mQ+F$. Hence $2r+s$ is the sum of three shifts of $Q,F$, and $s$ is the sum of two. Substituting $u=w+a+b$ gives

$$
    n=2^e(2w+a+b)(2r+s)+(w+a+b)s .
$$

Each of the three scalars $w,a,b$ occurs in five shifted products. The coefficient 2 on $w$ costs just one shift. Population is subadditive, even with coincident shifts, so $\nu(n)\le15M$.

It remains to check how many units of $M$ the construction length pays for. Put $D=e+h+m+2$ and $\eta=s/(2r)$. Since $F\le Q$ and $h,m\ge1$, $\eta\le3/8$. Direct division gives

$$
 \frac{n}{2^D wQ}
    =(1+R/2)(1+\eta)+2^{-e-1}(1+R)\eta
    <\frac43\frac{11}{8}+\frac14\frac53\frac38
    =\frac{191}{96}<2 .
$$

Count the additions after $w$: two to reach $u$, one to form $u+w$, $e$ to reach $P$, two to form $S,2P$, $h$ plus one to form $T$, $m$ plus one to form $V$, and $g$ to finish. Thus $L=i+D+5+g$ and $\lambda(n)\le D+\lambda(wQ)+1$. It follows that $2^{L-\lambda(n)}\ge16M$. This covers the entire remaining $d=2$ case.

**Consequence for a least counterexample.** Suppose $n$ were the least integer violating ordinary KS. No shortest chain for it can already have the displayed two-side form with the normalized right suffix ($e,h,m\ge1$ and at most the stated return), even if its prefix through $w$ has additional missing predecessors. If the side-sum estimate applies, the two physical constructions bound $w(B+C)$ and $zC$, both strictly between 0 and $n$, by leastness. Otherwise the six physical constructions above bound $vQ,vF$, also strictly between 0 and $n$, by the same argument. In either case $L=\ell(n)$ contradicts violation. This local exclusion makes no assertion that an arbitrary many-site chain can be brought to the normalized form.

### A labelled chain that the previous bounds leave

Use the prefix $1,2,4,5,8,13,26,52,104,208,213$, with $5=4+1$, $8=4+4$, $13=8+5$ and $213=208+5$. Double three times to $w=1704$, add 13 and then 213 to get $u=1930$, form $u+w=3634$ and double five times to $P=116288$. Form $S=P+u$, then $2P$ from $P$. Take $h=2$, $m=9$ and end at $V$ ($g=0$). These instructions specify every parent. The chain has 36 additions and ends at 536961482. The two missing sites are at 8 and $2P$. For this chain $Q=F=1$, $M=8$, and the new bound is $120\le128$. The previous deletion of the $bC$ term gave 535037469, below the binade boundary 536870912; adding back 1924013 crosses it and the earlier carry criterion misses. This example distinguishes sufficient conditions without asserting optimality.

Run `python two_side_check.py` with assertions enabled. The [checker](two_side_check.py) constructs physical suffixes and independently propagates their two coefficients. It checks 18,900 normalized rows; 16,740 satisfy the side-mass hypothesis and exercise both the $191/96$ and $16M$ estimates. The rows include 7,560 with $F<Q<2F$. It also checks 2,520 replacements with $h=0$, the labelled endpoint above, and a separate decomposition by the two individual uses of $S$. The pre-existing [right-side checker](check_four_right.py) covers the interval placement and consecutive-use replacements. The finite checks exercise the calculations; the inequalities give the all-length result.

The [independent count by the two uses of the saved value](two-injections.md) gives a useful sufficient condition even before normalizing the suffix. With $(a+b)/w<2/3$, it suffices that $s/r\le3/4$ for the actual multiplicities of $S$ and $2P$. It constructs the individual path counts by suppressing the other inputs.

The remaining two-site problem has $d=1$, i.e. $u=w+t$ with one earlier side operand. The [ancestry exchange](d1-ancestry.md), together with the present $d=2$ result, allows $t$ to be assumed an ancestor of $w$. The claim here concerns the length of the given construction. Applying it to ordinary KS at an endpoint requires a shortest chain with the stated properties.

**One-addition follow-up.** In the remaining case an ancestral operand must reach the boundary value in the fewest steps allowed by doubling. The [proof, examples and open case](one-side-growth.md) give the possible deviations, a way to bound the three contributions from earlier cuts, and a sufficient test for every continuation of a specified prefix. The [finite census](prefix-census.md) covers all such prefixes through index 12 with no suffix-length limit.
