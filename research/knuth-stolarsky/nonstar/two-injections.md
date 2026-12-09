# Two injected coefficients in the two-side-input case

This alternative to the [normalized-suffix calculation](two-side-closure.md) uses the construction bound for a physical prefix with at most one missing predecessor followed by star steps, as proved in the one-site manuscript subject to its stated dependencies. All lengths below count additions.

Let the physical prefix end in $w$ at index $i$, retain two earlier operands $a,b$, and construct $u=w+a+b$ by two successive star additions in either order. Next construct $u+w$, double $e\ge1$ times to $P$, form $F=P+u$, then $2P=P+P$. Every remaining step uses its predecessor. Two of them additionally use $F$, the only references to an operand before $2P$. Among the remaining steps let $M$ be the count excluding these two. Thus $L=i+e+M+7$. The prefix through $w$ contains at most one missing predecessor. No pure-doubling relation between $w$ and either side operand is needed.

Color the suffix by three path counts. Set the value of its initial vertex $2P$ to $(1,0,0)$. At the two uses of $F$ add respectively the formal vectors $(0,1,0)$ and $(0,0,1)$ to the predecessor. Every other gate adds the coordinate triples of its original parents. The endpoint triple is $(r,f,g)$. Write $s=f+g$, so $n=2Pr+Fs$. At the injections, let $R_1,R_2$ be the first coordinate of the predecessor, also that of the receiving gate. Then $R_1f\le r$ and $R_2g\le r$. Indeed, at the birth of its coordinate the inequality holds for every available triple; all later additions and intervening copies preserve it. In particular $s/r\le3/4$ if $R_1\ge2,R_2\ge4$.

## Length and size of each projection

The first coordinate has a star construction in at most $M$ additions, by retaining all ordinary gates and contracting the two injection copies. For $z=f$ or $g$, let $c_z$ count the ordinary gates with a zero parent in the corresponding coordinate (this includes all ordinary gates before its injection). Its positive coordinate sequence, with repetitions contracted, gives a physical star construction of $z$ in at most $M-c_z$ additions. Indeed, after its birth the preceding coordinate is positive. Adding zero copies it, and an addition with two positive operands is strictly increasing. Before birth all coordinates vanish.

We also have $r\le 2^{c_z}z$. After any prefix of gates let $d$ be the number of zero-parent ordinary gates so far. At each existing vertex with first coordinate $R$ and marked coordinate $Z$, maintain $R\le 2^d\max(1,Z)$. The inequality holds at the start and at the two injections. At an ordinary gate with two positive $Z$'s it adds. With a zero parent it persists upon increasing $d$ by one, since $\max(1,Z_1)+\max(1,Z_2)\le2\max(1,Z_1+Z_2)$. At the endpoint the marked coordinate is positive.

Put $V=2^{i+M-\lambda(wr)}$. For each original prefix operand $d\in\{w,a,b\}$ at index $j$, multiplying $d$ by this continued star construction is physical: start at $d$ and perform every retained star addition scaled by $d$. For the first coordinate $r$ the length is at most $j+M$; for each $z=f,g$ it is at most $j+M-c_z$. The bound $w\le2^{i-j}d$, together with the previous inequality, gives

$$
 \lambda(wr)\le i-j+c_z+\lambda(dz).
$$

Thus the one-site result bounds every $\nu(dz)$ by $V$, also for the choice $z=r, c_r=0$.

## Fifteen shifted positive terms

Let $B=2^e(2r+s)$ and $C=B+s$. The endpoint is $w(B+C)+(a+b)C$. Its part proportional to $r$ has three shifted terms, $2^{e+2}wr+2^{e+1}ar+2^{e+1}br$. Each of $f,g$ contributes six, since its coefficient is $(2^{e+1}+1)w+(2^e+1)a+(2^e+1)b$. Subadditivity gives $\nu(n)\le15V$.

When the earlier grouped side test failed, $(2^{\delta+1}-1)(a+b)<(1+B/C)w<2w$ where $\delta=i-\mathrm{index}(\max(a,b))\ge1$. In particular $(a+b)/w<2/3$. Suppose $s/r\le3/4$. In units of $2^{e+1}r$, $B\le11/8$, $C\le25/16$ and $B+C\le47/16$, using $e\ge1$. Hence

$$
 \frac{n}{2^{e+1}wr}<\frac{47}{16}+\frac{2}{3}\frac{25}{16}=\frac{191}{48}<4.
$$

As $wr<2^{\lambda(wr)+1}$, this implies $\lambda(n)\le\lambda(wr)+e+3$. The original budget is at least $16V$, proving the conclusion. The ratio criterion is sufficient for any physical suffix. It does not require a prescribed interior or terminal edge pattern.

The [companion checker](two_side_check.py) exercises 924,420 parameter rows, including 531,216 satisfying both ratio hypotheses and 402,696 of those with a nonpure prefix.
