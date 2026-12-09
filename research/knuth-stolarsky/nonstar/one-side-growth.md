# How fast the ancestral operand must grow

**Two-nonstar research update, 8 December 2026.** The remaining one-addition case $u=w+t$ is open. There are now restrictions on the actual steps **before** $w$. If the bounds below fail, the prefix must take the minimum possible number of steps from $t$ to $w$ under the rule that a value can at most double. After the first of these steps there can be at most one departure from doubling. In an important range there is no such departure. A separate projection of the labelled prefix deals with examples where these simple bounds miss.

These are construction bounds for fixed parents in a live, strictly increasing chain from 1 to $n$ of length $L$. They use the earlier [one-site](one-nonstar-step.md) and [serial](census-series-proof.md) proof candidates with their stated computer-assisted dependencies. Ordinary KS at a particular endpoint follows if a shortest construction satisfies a sufficient condition.

## A restriction on both sides of the last missing predecessor

After the [two-side result](two-side-closure.md), take $t$ to be an ancestor of $w$. Its index is $j$ and the index of $w$ is $i$. Write $d=i-j$; in this note $d$ always counts the steps **before** $w$. In the normalized chain, form $u=w+t$, $U=2w+t$, $P=2^eU$, then $S=P+u$ and $2P$. Double $2P$ another $h$ times, add $S$ to reach $T$, double $T$ another $m$ times to $X$, and add $S$ again to reach $V$. Here $e,h,m\ge1$. The first of the $g$ remaining additions may return to $X$ by forming $V+X$; all subsequent older operands are $V$ or newer. The right-side reduction and short-boundary rewrites in the cited proof use only the physical prefix through $P$, so they apply with one addition from $w$ to $u$ as well. Take all parameters from the resulting chain.

Writing the endpoint as $n=FV+HX$ and setting $Q=F+H$ gives $F\le Q\le2F$. The suffix gives a star construction for $Q$ in $g$ steps. With a return it gives one for $F$ in at most $g-1$ steps by contracting the first copy; otherwise $F=Q$. Set

$$
 r=2^{h+m}Q,\quad s=2^m Q+F,\quad D=e+h+m+2,\quad
 K=2^{\lambda(n)-D},\quad Y=2^{i+g}/K .
$$

Then $n=2Pr+Ss$, $L=i+D+4+g$, and the required population budget is $16Y$. Let $v$ be a prefix vertex at index $l$ through $S$. The original prefix through $v$ has at most one missing predecessor. Attaching the scaled star construction shows that both $vQ$ and $vF$ have population at most $2^{l+g-\lambda(vQ)}$. In the return case the one-step saving pays for a possible one-binade drop from $Q$ to $F$.

The [prefix calculation](prefix-reduction.md) proves that an unresolved case requires

$$
 UQ>(2-2^{-h})K,\qquad 2^d tQ<K .
$$

Here is how these inequalities arise. The ratio $s/(2r)\le3/8$ gives $UQ>K$ because $n/2^D\le(25/32)UQ$. The high contribution $2Pr$ is a shift of $UQ$ and costs at most $4Y$. The multiplier $s$ has a star construction of length $m+1+g$ starting with $2^m,2^m+1$ and using these as the two suffix inputs. Thus if $Ss\ge2^{e+m+1}K$, the other contribution costs at most $8Y$. Failure forces $UQ>(2-2^{-h})K$. In particular $wQ>K/2$. Expand $n=2^e(2w+t)(2r+s)+(w+t)s$: each of $w,t$ occurs five times multiplied by a shift of $Q$ or $F$. If $2^d tQ\ge K$, the five $w$ terms each cost at most $2Y$ and the five $t$ terms at most $Y$, giving $15Y$.

Two further tests narrow the same branch. If $uQ\ge K$, the three shifted $U$ products cost at most $4Y$ each and the two $u$ products at most $2Y$ each, exactly the allowance. If $SQ\ge2^{e+1}K$, use the expansion

$$
 n=2^{e+h+m+1}UQ+2^m SQ+SF.
$$

The three caps are at most $4Y$ each. Thus a survivor also has $uQ<K$ and $SQ<2^{e+1}K$. Since $U=2u-t$, the first two bounds give $t/u<2^{-h}$. Also $2^{-e}uQ=SQ/2^e-UQ<2^{-h}K$, while $uQ>UQ/2>3K/4$. In particular

$$
           w>(2^h-1)t,\qquad h\le d,\qquad h\le e .
$$

## What the prefix can look like

Combining the bounds on $UQ$ and $tQ$ gives

$$
  d=\lceil\log_2(w/t)\rceil,\qquad
  \frac{w}{2^dt}>1-2^{-h-1}-2^{-d-1}.
$$

For the first assertion $2^{d-1}t<w\le2^dt$ follows from $wQ>K/2$, $2^dtQ<K$, and chronological growth. For the second, subtract $tQ$ from $UQ$ to bound $2wQ$. When $d\ge2$ the ratio exceeds $5/8$. At a step after the first that fails to double, two successive steps together grow by a factor of at most three instead of four. Two nonadjacent departures therefore give relative growth at most $(3/4)^2$. Two consecutive departures grow by at most five over three steps, giving at most $5/8$. Hence at most one of the steps after the first can fail to double. When $h,d\ge2$, even a single such step gives at most $3/4$, below the strict bound.

For $h\ge2$ this has a particularly simple consequence. Either $w=2^dt$, which is covered by the serial theorem, or the only remaining form is

$$
   y,\quad t=y+v,\quad t+y,\quad 2(t+y),\quad\ldots,
   \quad w=2^{d-1}(t+y),\qquad v<y<t .
$$

The entries $y,t$ must be **consecutive** in such a representative. Ancestry forces the first gate after $t$ to use $t$, and the growth estimate forces its other parent $y$ to exceed $t/2$. All intermediate gates from $y$ to $t$ must then lie on a single path. A possible missing predecessor at its entrance can be exchanged away. For at least three intermediate additions a sum over this path fits the population budget. For exactly two additions one can combine their side operands first; when that test misses the endpoint has thirty shifted contributions against an allowance of thirty-two. The [proof with the two-addition calculation](prefix-reduction.md) gives the length, binade, and liveness arguments, including a further growth restriction on $v$. For $h=1$, a later exceptional step is still possible; its [location and attainable values](exceptional-step.md) are tightly constrained.

## Using more of the labelled ancestry

One last-edge deletion is worth trying first. Write $n=2^mTQ+SF$. Starting from $P$, double to $Z$, then add $P$ and $u$ successively to reach $T$. This preserves the original cost through $T$ and makes all those gates star. Attaching $m$ doublings and the star chain of $Q$ builds $2^mTQ$ in $L-1$ steps with at most the first missing predecessor. Write $\epsilon=1$ in the return case and $0$ otherwise. The construction of $SF$ saves $h+m+3+\epsilon$ gates. Moreover $n/(SF)=2^m(T/S)(Q/F)+1<2^{h+m+2+\epsilon}$, since $T/S<2^{h+1}+1$. Thus $SF$ costs at most half the original population budget. If deleting $SF$ keeps the endpoint binade, both halves fit. Otherwise $2^mTQ>n/2$ costs at most the whole budget, and $\nu(SF)\le\lambda(n)-\lambda(SF)$ suffices because adding it forces at least that many carries. At $n=65{,}987$ this last check succeeds: $SF$ has six ones and at least seven carries are forced.

The simple estimates can miss even on a prefix growing as fast as required. Each of $UQ,SQ,SF$ also admits the following certificate. Cut the given prefix at an index $k\le i$. Regard the values $a_0,\ldots,a_k$ there as independent inputs and propagate their coefficients through the actual labelled gates. For $b=U$ or $S$, this gives $b=\sum_{l\le k}c_l a_l$ with nonnegative integral $c_l$. For $S$, the coefficients can equivalently be obtained from $S=2^eU+u$.

Write $c_l=2^{v_l}o_l$ with $o_l$ odd, omitting zero coefficients. For $f=Q$ take $g_f=g$. For $f=F$ take $g_f=g-1$ with a return and $g_f=g$ otherwise. If a star construction for $o_l$ in $b_l$ additions is known, its contribution to the population of $bf$ is at most

$$
   \min\left(2^{l+b_l+g_f-\lambda(o_l a_l f)},\quad
               \nu(c_l)\,2^{l+g_f-\lambda(a_l f)}\right).
$$

For the first bound concatenate the prefix through $a_l$, the scaled star construction of $o_l$, and the scaled star construction of $f$. The resulting chain has at most one missing site. The second bound expands $c_l$ in binary and sums the caps of the shifted copies. Summing the minima is valid by subadditivity. Each of the three products may choose its best cut independently, since each is a bound on its own scalar population. The same reasoning permits separate bounds on $Uf$ and $uf$ in $Sf$. No claim about simultaneous construction of the three products is needed.

At a labelled endpoint $n=16{,}925{,}236$ the earlier deletion tests miss and the direct three-product caps sum to 320 against an allowance of 256. Take the prefix

    1 2 4 8 9 16 32 64 128 256 265 530 1060 1069 2129

with $9=8+1$, $16=8+8$, $265=256+9$, $1069=1060+9$ and $2129=1069+1060$. The other prefix steps are doublings. Use $w=2129$, $t=1069$, $e=2$, $h=1$, $m=3$. After the return $V+X$, make five star additions with older operand indices $1,1,0,3,3$ counted from $V$ as index zero. This gives $F=10$, $Q=19$ and $L=32$. Cutting at 265 to bound $UQ$, and at 16 to bound $SQ,SF$, gives $40+64+64=168\le256$. The two relevant identities are $U=3\cdot9+20\cdot265$ and $S=106\cdot9+1472\cdot16$. The [executable checker](ancestral_projection.py) reconstructs the chain and its caps. A [projection of the entire suffix](whole-projection.md) gives an independent bound of 192 on this example.

## A single prefix can certify every suffix

There is a simpler sufficient test when the prefix numbers are known. Set

$$
   b=\left\lceil\log_2\frac{22U+3u}{16}\right\rceil .
$$

If $3\nu(U)+2\nu(u)\le2^{i+5-b}$, the construction bound holds for **every normalized suffix** of this prefix, of arbitrary length. Indeed, put $G=2^{g-\lambda(Q)}$. The star construction bounds $\nu(Q),\nu(F)$ by $G$. Expanding each integer multiplier in binary therefore gives $\nu(n)\le[3\nu(U)+2\nu(u)]G$. Also $s/(2r)\le3/8$ and $e\ge1$ give $n/(2^DQ)\le(22U+3u)/32$. Since $Q<2^{\lambda(Q)+1}$, we obtain $\lambda(n)\le D+\lambda(Q)+b-1$. The original budget is at least $2^{i+5-b}G$, as required. This argument uses the star proof for the suffix factors; the numerical prefix itself is given explicitly.

In the preceding example $i=14$, $U=5327$, $u=3198$. Each has eight ones, and $(22U+3u)/16=7924.25<8192$. The sufficient comparison is $40\le64$. Thus this same prefix is covered for every allowed $e,h,m$ and terminal suffix. The bound $168\le256$ above illustrates an independent method on one particular construction.

For each surviving $h\le d$ one may replace the coefficient $3\nu(U)+2\nu(u)$ in the sufficient test by $\nu((2^{h+1}+1)U)+\nu(U)+2\nu(u)$. To see this, collect the two shifted $UQ$ terms into $2^{e+m}(2^{h+1}+1)UQ$ before counting them. This saves whenever the two binary copies of $U$ carry. For example $t=324,w=341$ has $d=1$ in a surviving prefix. At its minimum prefix index 11 the original bound gives 34 against 32; the combined bound is 25.

Two further [star replacements](exceptional-step.md) work for any prefix. With no return below $V$, the cases $m=h+1$ and $m=h+2$ have same-length star continuations after $P$. When the next gate is $V+X$ and $V$ is never used after it, the corresponding cases are $m=h$ and $m=h+1$. The extra condition matters when a later gate needs both outputs.

**Exhaustive finite-prefix result.** At every index $i\le12$ the normalized case is covered, with no bound on the suffix length. The unpruned census through index 11 enumerated 174,234,975 nonempty numerical prefixes and found 62,815 distinct ordered pairs $(t,w)$. The index-12 run skipped subtrees only when the uniform estimate already certified every descendant up to the requested index. One pair, $(t,w)=(341,648)$, needed a sharper test. It forces $d=h=1$. Splitting by the possible binade of $UQ$ gives population caps of 33 against 64 and 31 against 32, in units of $2^{g-\lambda(Q)}$. These exhaust the possibilities for this pair. The [census proof, counts and reproducer](prefix-census.md) give the interval endpoints, exact comparisons and subtree criterion.

The open issue is to account uniformly for the remaining almost-doubling prefixes or to prove that a suitable decomposition always suffices. The inequalities above do not imply either conclusion. The [growth checks](prefix_reduction_check.py), [exceptional-step checks](near_max_check.py) and [labelled controls](one_side_controls.py) accompany the argument.

**Paired descent, 8 December 2026.** The [two-input proof and handoff](two-live-values.md) now cover every normalized one-addition suffix with at least two doublings between the last hole and the first reuse of the saved value, for arbitrary prefix length. The residual case has one such doubling, a narrow binade range, and a first nonstar step that skips exactly one entry.
