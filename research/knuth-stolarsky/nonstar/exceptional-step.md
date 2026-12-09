# The prefix in a surviving one-addition case

Assume the earlier one-site and serial bounds. In the [two-addition proof](two-side-closure.md) use its normalized right suffix, but use the one-addition left boundary $u=w+t$, $U=w+u=2w+t$. The one-addition ancestry exchange and the two-addition result allow $t$ to be taken as an ancestor of $w$. Write $i,j=i-\delta$ for the indices of $w,t$, $e$ for the doublings from $U$ to $P$, $S=P+u$, and $h,m,F,Q,g$ for the right-side quantities of the normalized proof. In particular $r=2^{h+m}Q$, $s=2^mQ+F$ and $F\le Q\le2F$. The integer endpoint is $n=(2r+s)P+su$. Set $\eta=s/(2r)$. All conclusions concern the labelled chain.

The physical last-site caps may be reapplied after the same-length absorption of an interior right jump. In the normalized form the ordinary right jump system has independence mass $Q/2^a$, where $a$ counts the chronological doublings after $V$. Indeed suppressing both injections gives right endpoint $2^{h+m}Q$ from 1; dividing out all $h+m+a$ right doublings gives that independence mass. Thus, after multiplying the hard-binade inequalities of the last-site proof by $2^a$, the necessary conditions are $PQ>3K/2$, $SQ<2K$ and $n\ge4K2^{h+m}$ with $K=2^{\lambda(SQ)}$. Here $\lambda$ is the floor binary logarithm. Consequently, if $k=\lambda(UQ)$ and $W=2^k$, then $K=2^eW$, $UQ>3W/2$, and $\lambda(n)=k+e+h+m+2$; the upper bound follows from $PQ,SQ<2K$ and $s/(2^{h+m}Q)\le3/4$. The small-step budget is thus $4M$ for $M=2^{i+2+g-k}$. If the reapplied four-crossing argument ends earlier, the construction is already settled.

For a prefix value $v$ at index $l$, write $c(v)=2^{l+g-\lambda(vQ)}$. This caps the populations of both $vQ$ and $vF$. With a return, the construction of $F$ costs one step less; otherwise $F=Q$. In particular $c(U)=M$. If $uQ\ge W$, then $c(u)\le M/2$. Now $n=2^{e+h+m+1}UQ+2^mSQ+SF$, and $S=2^eU+u$, giving total cost at most $M+2(M+M/2)=4M$. Otherwise $uQ<W$. Since $wQ=UQ-uQ>W/2$ and $2wQ<UQ<2W$, we have $c(w)=M/2$. If $c(t)\le M/4$, expanding $U=2w+t$ and $u=w+t$ gives total cost at most $5(3M/4)<4M$. By $w\le2^\delta t$, necessarily $c(t)\le c(w)$. The unresolved possibility therefore has $c(t)=M/2$ and $2^\delta tQ<W$. Two useful strict inequalities follow:

$$
 {w\over 2^\delta t}>{3\over4}-2^{-\delta-1},
 \qquad {w\over 2^\delta t}>1-\eta-2^{-\delta-1}.
$$

The first uses $2wQ+tQ>3W/2$. For the second, the endpoint bound gives $UQ+\eta SQ/2^e\ge2W$, so $UQ>2(1-\eta)W$. Also $U/u=2-t/u\le2-1/(2^\delta+1)$ while $uQ<W$. Thus

$$
 2^h < (2^\delta+1)(1+2^{-m}F/Q).
$$

In fact $h\le\delta$. If $h\ge\delta+1$, then $2<(1+2^{-\delta})(1+2^{-m})$, impossible if either index is at least two. The only candidate would be $\delta=m=1,h=2$, requiring $F/Q>2/3$. Without a return, $m=1$ admits the one-doubling star replacement in the [right-suffix lemma](four-right-normal.md). With a return, the single interval from $V+X$ back to $X$ is the only ordinary right interval lost when one starts at the second injecting gate $V$. Suppressing the return's $X$ operand changes the ordinary right mass from $Q/2^a$ to $F/2^a$. The necessary full second-use cap from the [right-side transfer](two-side-closure.md) requires $Q/F>(3/4)2^1=3/2$. Thus every residual return has $F/Q<2/3$, also excluding this candidate.

### Which steps can fail to double?

For $\delta\ge2$ the first growth inequality is strictly greater than $5/8$ (for $\delta=2$ equality holds in the threshold). Among steps $j+2,\ldots,i$ at most one can fail to double the immediate predecessor. Each such step has value at most $3$ times the value two indices back. Two nonadjacent such steps therefore cost a growth factor of at most $(3/4)^2$ relative to pure doubling. Two consecutive exceptions have combined value at most five times the value three indices back: from $x$ the next value is at most $2x$, the next at most $3x$, the last at most $5x$. If $\eta+2^{-\delta-1}\le1/4$, even one exception is impossible. This includes all $h\ge2,\delta\ge3$ and $h\ge3,\delta\ge2$.

Write $p$ for the first value after $t$.

* With no subsequent exception, $w=2^{\delta-1}p$ and $p=t+v$ for an earlier $v\le t$. Ancestry forces the use of $t$ at $p$.
* With an exception at $j+2$, $w=2^{\delta-2}(p+b)$ with $b\le t$, and $(2t-p)+(t-b)<2^{1-\delta}t$. Indeed the exceptional gate must exceed $5t/2$ and therefore uses $p$. Either $p$ uses $t$, or $b=t$ by ancestry.
* With an exception at $j+d$ where $d\ge3$, $w=3\cdot2^{\delta-3}p$, $p=t+v$ and $2t-p<t/(3\cdot2^{\delta-2})$. To see this, any one exception bounds $w$ above by $3\cdot2^{\delta-2}t$, and $2w+t>3\cdot2^{\delta-1}t$ bounds its deficit from this upper limit strictly below $t/2$. Since $d\ge3$ one can also bound $w\le3\cdot2^{\delta-3}p$, giving the asserted estimate on $2t-p$. At the exceptional step the immediate predecessor must enter, since that predecessor doubled. Its largest possible other operand is the value one step further back. When $d=3$, any smaller other operand loses at least $p-t>t/2$ even before the remaining doublings. For $d\ge4$ the loss would be at least $2^{d-4}p>t/2$. Hence the maximum is achieved. Only $p$ feeds the doubling and tripling segment, so ancestry forces $p$ to use $t$.

These restrictions in themselves are necessary conditions on a surviving construction. They give no counterexample. They are much stronger than the inequality $w\le2^\delta t$ and permit unbounded indices and suffix length.

### When the two runs of doublings differ by one or two

The following are exact star replacements, valid independently of the growth restrictions on $t,w$. Keep the complete prefix through $P$, including the older $u$. Originally the chain forms $S=P+u$, skips $S$ to make $2P$, makes $h$ doublings to $Z=2^{h+1}P$, forms $T=Z+S$, makes $m$ doublings to $X=2^m T$, and forms $V=X+S$. That costs $h+m+4$ gates after $P$. Assume first that there is no return below $V$ in the suffix.

Take $h+1$ consecutive doublings from $P$ to $Z$, then append $E=Z+u$. We have $T=E+P$.

* If $m=h+1$, make $m$ doublings from $E$, add $E$, and add $P$. Because $2^mP=Z$, this gives $2^mE+E+P=2^mT+S=V$. The number of gates is $(h+1)+1+m+2$.
* If $m=h+2$, add $P$ to $E$ to get $T$, add $E$ to $T$, double $h+1$ times, and add $T$. Since $Z=2^{h+1}(T-E)$ and $V=(2^m+1)T-Z$, the result is $2^{h+1}(T+E)+T=V$. The number of gates is $(h+1)+1+1+1+(h+1)+1=h+m+4$.

Each new gate uses its immediate predecessor. Both replacements preserve $V$, so every subsequent gate can be kept. Hence the construction through the same $n$ has at most the first missing predecessor. The one-site theorem gives KS for this construction.

If instead the suffix starts by returning from $V$ to $X$ to make $Y=V+X$, suppose $V$ itself has no use after $Y$. All later gates then use values from $Y$ onward. Since $Y=2^{m+1}T+S$, use the replacements with exponent $m+1$. They cost $h+m+5$ gates after $P$, exactly the old cost to $Y$. This proves the return case for $m=h$ and $m=h+1$ under that additional hypothesis.

Retaining both $V$ and $Y$ poses a separate issue. For $e=h=1$ and $m=3$, treating $w,t$ as independent positive inputs gives $V=173w+91t$ and $Y=341w+179t$. An exhaustive two-coordinate calculation finds no extension by at most 12 star gates starting at $w$ with only $w,t$ available that passes through $V$ and ends at $Y$. This is a formal obstruction to a universal two-input repair at these parameters. Earlier numeric inputs in an actual chain could enable other rewrites.

Run [near_max_check.py](near_max_check.py) with assertions enabled for the prefix shapes, the bounds, the four same-length replacements and the two-coordinate obstruction.
