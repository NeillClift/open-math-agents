# The right suffix at four crossings

Research note, 8 December 2026. The [five-crossing note, §5](five-crossings.md) proved a left-prefix reduction for a possible counterexample with one missing predecessor. Here the full binade cost of the second later link forces a corresponding restriction on the right. Several of the remaining chains then have explicit star realizations at the same or shorter length. The construction statements are unconditional. Drawing the Knuth–Stolarsky bound for their endpoints uses the star-chain theorem in the preceding work, which is computer-assisted and awaits independent review.

## The normal form

Fix the parents in a strictly increasing, live chain. Use the hypotheses remaining in §5. The sole step missing its predecessor is at index $t$, and the local values at $t-2,t-1,t$ are $P,b=P+u,2P$, with $P>3u$. Exactly two later jumps cross the cut, at indices $r<s$, both using $b$. All other steps after $t$ use their immediate predecessors. The prefix through $P$ is star. Write $H$ for all noncrossing jump intervals, $h=|H|$, $A=P(H)$ for their weighted independence sum, $g=\lfloor\log_2 A\rfloor$, $K=2^g$, and $U=2^{h-g}$. A jump to parent $j<i-1$ occupies the integer sites $(j,i]$; its weight counts chronological doublings in those sites. Here $A>3K/2$, and the population bound on the link $H_s$ of the second later jump equals $U$.

Let $D_s=H\setminus H_s$ and $c=|D_s|$. These are exactly the ordinary right jumps with lower endpoint $j<s$; their lower endpoints must be at least $t$. Full cost means $\lfloor\log_2 P(H_s)\rfloor=g-c$, so

$$
\frac{A}{P(H_s)} > \frac34\,2^c .
$$

Every interval in $D_s$ therefore has weight zero, and these intervals are pairwise disjoint. Indeed, given any independent selection from $H_s$, adding vertices from $D_s$ increases its total extension weight by a factor at most $2^c$. One weight of at least one lowers this upper bound to $(1+1/2)2^{c-1}$; a conflicting pair lowers it to $3\cdot 2^{c-2}$. Either contradicts the strict inequality after summing over selections.

The following describes exactly the possibilities this necessary condition leaves for the locations of ordinary right jumps up to the cut at $s$. Further estimates may exclude some of them.

1. All steps from $t+1$ through $r-1$ are doublings. The first ordinary nondoubling there would have an earlier right parent. It cannot occur at $t+1$; any later first such jump contains the preceding doubling.
2. Between $r$ and $s$, there can be one ordinary nondoubling, precisely at $r+1$, and its other parent is $a_{r-1}$. An ordinary jump following a doubling would contain its mark; one following another ordinary jump would overlap it at the preceding site. At $r+1$, any parent earlier than $r-1$ either lies left of $t$ or crosses the doubling at $r-1$.
3. After $s$ an ordinary jump back to an index below $s$ can occur only at $s+1$. If $s+1$ is a doubling, a later return contains its mark. Otherwise the step at $s+1$ itself returns, and two returns would meet at site $s$. For $s>r+1$, its older parent must be $a_{s-1}$. A still earlier parent would cross the mark at $s-1$, or overlap the allowed ordinary jump there in the exceptional case $s-1=r+1$. For $s=r+1$, the older parent can be $a_r$ **or** $a_{r-1}$. Anything earlier crosses the mark at $r-1$ or lies left of $t$.

Thus after a return at $s+1$ the rest of the chain uses only entries from $s$ onward. A repair that retains both $a_s$ and $a_{s+1}$ can append this arbitrary suffix. With no return, it suffices to retain $a_s$.

## Explicit replacements

Put $Z=a_{r-1}=2^qP$, where $q\ge1$ includes the doubling of $P$ at the hole, and put $T=Z+b$. Unless indicated, retain the original prefix through $P$. Each listed addition uses the immediately preceding value.

**No doubling between uses.** If $s=r+1$, put $V=a_s=Z+2b$. When there is no return, or the return uses $Z$, double $q$ times to $Z$, then add $2P,u,u$. Both $Z$ and $V$ survive at the original cost of $q+3$ steps after $P$. If the return uses $T$, its value is $Y=V+T$. Double $q-1$ times to $D=Z/2$, use two additions to form $E=D+P+u=V/2$, and then form

$$
V=2E,\qquad V+E,\qquad (V+E)+D=Y .
$$

This preserves $V,Y$ in $q+4$ steps, the original count. The possibility $q=1$ just means $D=P$.

The other possibility has $s=r+2$ with the ordinary jump at $r+1$. Its value is $W=T+Z=2Z+b$ and $V=a_s=W+b=2T$. Build $Z$ by doubling, add $P,u$ to obtain $T$, and double to $V$. This saves one step if there is no return. A return has value $Y=V+W$. From $V$ add $T$, then $Z$, to get $Y$, preserving both boundary values in the original $q+5$ steps.

**Absorbing the interior ordinary jump.** If that jump forms $W=T+Z$ and at least one doubling follows it before $s$, its input $T$ has no other use. The normal form proves this even when the return at $s+1$ occurs. Replace $Z,T,W$ by $Z,2Z,2Z+b=W$. This increases $q$ by one and removes the interior ordinary jump at unchanged length. Strict increase holds since $b<Z$. We may consequently work with a first use $T=Z+b$, then $\beta\ge1$ ordinary doublings to $X=2^\beta T$, then the second use $V=X+b$. A return, if present, gives $Y=V+X$.

**One or two doublings.** Build $D=Z/2$, then $E=D+b$ by adding $P,u$; this costs $q+1$ steps after $P$. From the two available values $D,E$:

- For $\beta=1$, $V=D+3E$. Starting from $E$, add $D,E,E$. The total is the original $q+4$ steps.
- For $\beta=2$, $V=3D+5E$. Starting from $E$, form $D+E,D+2E,2D+3E,3D+5E$. The total is the original $q+5$ steps.

These two constructions preserve an arbitrary suffix when there is no return. There is one more case: when $\beta=1$ and there is a return but $V$ has no use after $Y$, the second construction gives $Y=3D+5E$ directly, again at the original length.

**Matching powers in the left prefix.** Suppose $P=2^e u$ is reached from $u$ by $e$ consecutive doublings. For the normalized form with $\beta\ge1$, all three relations $q=e-1,e,e+1$ admit same-length star constructions retaining both $b$ and $T$. They therefore cover every separation and both boundary values $V,Y$. For $q=e$, double $b$ exactly $q$ times to $Z+P$ and add $u$. For $q=e+1$, add $P$ to $b$, double $q-1$ times to $Z+P$, and add $u$. For $q=e-1$, instead keep the prefix through $P/2$, form $v=P/2+u$ and $b=v+P/2$, double $b$ exactly $q$ times to $Z+P/2$, then add $v$ to get $T$. The two steps replacing $P,b$ have the same cost. Once $T$ is reached, continue through $X,V$ and the original suffix. Independently, $P=4u$ has the simpler local replacement $u,2u,3u,5u,8u$ for $u,2u,4u,5u,8u$. This keeps both $b$ and $2P$; any original right suffix is valid because both later crossings use $b$.

## What is still open

Reproducing the two boundary values by a star chain can itself cost an extra step. The chain

    1 2 4 8 16 17 32 64 81 162 179 341

has $P=16,u=1,q=2,\beta=1$; its hole is $32=16+16$. The boundary values are $179,341$. An exhaustive search from 1 finds no star chain of length at most 11 containing 179 and ending at 341. Appending $520=341+179$ illustrates why a suffix may require both. This is a computational obstruction to a specific two-value replacement. It gives no counterexample to the population inequality. The [checker](check_four_right.py) verifies the bound on this small enumeration, the interval-location argument on short parent-labelled right suffixes, and the algebraic replacements.
