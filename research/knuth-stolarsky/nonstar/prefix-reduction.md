# Growth from the ancestral side operand to the boundary

This reduction concerns the normalized one-addition case of the [two-site problem](two-side-closure.md). It uses the one-site construction theorem and its serial extension with their stated computer-assisted dependencies. The implied depth bounds on the physical prefix are necessary conditions for failure of the population estimates.

Fix the labelled chain and use a normalized representative after the right-side exchanges. Write $t$ at index $j$, $w$ at index $i$, and $d=i-j\ge1$. Here $d$ is the distance **from $t$ to $w$**; the distance from $w$ to $u=w+t$ is always one. Set $U=2w+t$, $P=2^eU$, $S=P+u$. The chain makes $2P$, doubles it $h$ times, adds $S$, doubles $m$ times, and adds $S$ again to reach $V$. Denote the value just before $V$ by $X$. Here $e,h,m\ge1$. The first of $g$ subsequent additions may make $V+X$; all other inputs are $V$ or later. The original prefix before $w$ can have at most one missing predecessor.

Write $n=FV+HX$ and $Q=F+H$. As in the two-side proof, $F\le Q\le2F$. The factor $Q$ has a star construction of length $g$; with a return the factor $F$ has one of length at most $g-1$, and without a return $F=Q$. Set

$$
 r=2^{h+m}Q,\quad s=2^mQ+F,\quad D=e+h+m+2,\quad
 k=\lambda(n)-D,\quad K=2^k,\quad Y=2^{i+g-k}.
$$

Thus $n=2Pr+Ss$, $L=i+D+4+g$, and the required population allowance is $16Y$. All quantities below, including $h$, are evaluated on the normalized chain. Absorbing a legal interior ordinary addition can change $h$; its old value is unnecessary.

**Two estimates.** First, $UQ>K$. Indeed with $\eta=s/(2r)\le3/8$,

$$
    n/2^D=UQ(1+\eta)/2+2^{-e-1}uQ\eta
          \le(25/32) UQ .
$$

The shifted $2Pr$ has population $\nu(UQ)\le4Y$ since the prefix through $U$ has length $i+2$. For $s$ there is an independent star construction: double from $1$ to $2^m$, add $1$, then replay the suffix using the inputs $X'=2^m$, $V'=2^m+1$. This constructs $s$ in $m+1+g$ additions. The prefix through $S$ has length $i+e+3$ and still has only the earlier missing site. Hence if $Ss\ge 2^{e+m+1}K$, its population is at most $8Y$, closing the case. Otherwise $Ss/2^D<K/2^{h+1}$, and $n/2^D=UQ/2+Ss/2^D\ge K$ forces

$$
                       UQ>(2-2^{-h})K\ge3K/2 .
$$

In particular $wQ>K/2$, since $U<3w$. Consequently both $wQ,wF$ cost at most $2Y$, using the star constructions above and the saved step when $F$ can lose a binade. Likewise if $2^d tQ\ge K$, both $tQ,tF$ cost at most $Y$, since $t$ is available $d$ gates earlier. The identity

$$
                  n=2^e(2w+t)(2r+s)+(w+t)s
$$

has exactly five shifted occurrences for each of $w,t$: the three terms in $2r+s$ and the two in $s$. Their total cost is at most $5(2Y)+5Y=15Y$. Thus an unresolved case must have $2^d tQ<K$ as well.

**Growth lemma.** Both failures imply

$$
    2^{d-1}t<w\le2^dt,\qquad
    \frac{w}{2^dt}>
       1-2^{-h-1}-2^{-d-1}.
$$

For the first statement compare $wQ>K/2$ with $2^dtQ<K$ and use the ordinary chronological doubling bound. For the second note $2wQ=UQ-tQ>(2-2^{-h}-2^{-d})K$ and divide by $2^dtQ<K$. In particular $d=\lceil\log_2(w/t)\rceil$. If $d\ge2$, the ratio is strictly greater than $5/8$. When also $h\ge2$, it is strictly greater than $3/4$.

Call an addition a deviation if its value is less than twice its immediate predecessor; this covers additions that omit the predecessor too. A deviation at $p\ge j+2$ gives $a_p\le a_{p-1}+a_{p-2}\le3a_{p-2}$. Two nonadjacent deviations each charge a disjoint pair of steps, so $w/(2^dt)\le(3/4)^2$. Two consecutive deviations at $p,p+1$ give $a_{p+1}\le a_p+a_{p-1}\le5a_{p-2}$ and hence ratio at most $5/8$. Both contradict the strict bound. Thus for every $d\ge2$ at most one addition *after the first* can deviate; if $h\ge2$ all of them must double. The argument applies to parent-labelled nonstar steps because an older maximum operand is no larger than $a_{p-2}$ whenever the immediate predecessor is omitted.

**One remaining nearby pair when $h,d\ge2$.** If the first step after $t$ also doubles, then $w=2^d t$, already a serial case. If that step omits $t$, it is the earlier hole. Every bypassed prefix entry except $t$ has no use anywhere after it, and $t$ itself is used only in the star addition $u=w+t$. Whole-block removal eliminates this hole without increasing the length. Otherwise

$$
                           w=2^{d-1}(t+y),\qquad t/2<y<t.
$$

The lower bound follows from $w/(2^dt)>3/4$. Let $l$ be the index of $y$ and $b=j-l$. All entries strictly between $y$ and $t$ must reach $t$ by liveness: the subsequent construction retains only $y,t$ from there. No gate through $t$ can have two parents greater than $y$ because $t<2y$. Following the unique such parent backwards from $t$ therefore visits every intermediate entry. If the earlier hole lies in this segment, it must be its first step, making $c=p+v$ immediately after $y$ with larger parent $p<y$. The bypass through $y$ is a star block $z_1,\ldots,z_M=y$ above $p$, of the form $z_s=p+v_1+\cdots+v_s$ using operands through $p$. The total increment from $c$ to $t$ is less than $y<2p$, so at most one of these later increments uses a bypassed operand. If there is none, the whole block has the sole later exit through $y$ in $t+y$ and can be moved to that addition. If it uses $z_s$, write $t=c+z_s+A$ for the sum $A$ of all other increments. Retain the prefix through $z_s$, add $p$, then $v$, then the terms of $A$ to reach $t$. Add $z_s,v_{s+1},\ldots,v_M$ to reach $t+y$. Both $t$ and $t+y$ survive in the original number of gates, and all rebuilt steps are star. This is the same spine exchange as in the earlier two-side analysis, now with no additional small operand to retain.

We may therefore assume $t=y+\sum_{\alpha=1}^{b}v_\alpha$ along a star spine. Every $v_\alpha$ is strictly earlier than $y$, since all increments together total $t-y<y$. Set $B=2^e(2r+s)$, $C=B+s$, and $G=B+C$. The endpoint splits as

$$
 n=yJ+\sum_\alpha v_\alpha J',\qquad
 J=2^dG+C,\quad J'=2^{d-1}G+C.
$$

Let $T=L-i-2$ count the gates after $U$. To build $2^aG+C$, first double from 1 to $2^a$, add 1, then add $2^a$. Send $2^a+1,2^{a+1}+1$ into the $u,U$ inputs of the original core, in order, and perform the remaining $T$ gates. This costs $a+2+T$ with one missing site. The serial construction for $yJ$ has length $l+d+2+T=L-b$. For $v_\alpha$ at $l_\alpha<l$ the corresponding length is $l_\alpha+d+1+T=L-b-1-(l-l_\alpha)$. Also $n<2yJ$ and $n<4yJ'\le 2^{2+l-l_\alpha}v_\alpha J'$. Each term thus costs at most the fraction $2^{1-b}$ of the original budget. This closes $b\ge3$, since $(b+1)2^{1-b}\le1$, and also $b=2$ if the two increments coincide (they combine into one shift). Hence a surviving nonpure prefix in this range has $y$ only one or two additions before $t$, with distinct increments in the latter case.

**Two steps from $y$ to $t$ close as well.** Suppose $b=2$ with distinct increments, put $z=v_1+v_2=t-y<y$, and write $l-\delta'$ for the later index of these increments. This part works for every $h\ge1,d\ge2$ once the displayed spine and the pure run from $t+y$ to $w$ are available. The product $yJ$ is reached in $L-2$ additions and exceeds $n/2$. The product $zJ'$ is reached by constructing through the later increment, adding the other, then adjoining the one-site factor. Its length is at most $L-\delta'-2$. Thus if $2^{\delta'+1}zJ'\ge2^{\lambda(n)}$, both terms are covered by half the population budget. Otherwise $(2^{\delta'+1}-1)zJ'<yJ$. Since $G=B+C<2C$, the ratio $J/J'$ is less than $(2^{d+1}+1)/(2^d+1)$. Therefore

$$
 R:=z/y < \frac{2^{d+1}+1}{3(2^d+1)}
           \le \frac{2^d-1}{2^d+1} .
$$

The weak inequality is precisely $2^d\ge4$. Now $U=2w+t=2^d(2y+z)+(y+z)$, so $U/(2^d y)=2+R+2^{-d}(1+R)<3$. The already necessary $UQ>3K/2$ gives $yQ>K/2^{d+1}$. In particular $\lambda(yQ)\ge k-d-1$. Write $M_y=2^{l+g-\lambda(yQ)}$. All products of $Q$ or $F$ by $y,v_1,v_2$ have population at most $M_y$ by the physical prefix construction and $y\le 2^{l-l_\alpha}v_\alpha$. Expand

$$
 n=2^{d-1}(2y+v_1+v_2)G+(y+v_1+v_2)C .
$$

Each of $G=2^{e+1}(2r+s)+s$ and $C=2^e(2r+s)+s$ is five shifted $Q,F$ terms. This gives at most $30M_y$ in total. As $L=l+d+D+6+g$ and $\lambda(n)=k+D$, the original budget is at least $32M_y$. This closes $b=2$. In particular when $h,d\ge2$ every surviving nonpure branch has **consecutive** $y,t$, with $t=y+v$ for $v<y$.

**A further condition on the preceding side operand.** In that surviving branch put $d'=l-\operatorname{index}(v)$ and $K'=K/2^d$. From $wQ>3K/4$ and $w=2^{d-1}(t+y)<3\cdot2^{d-1}y$, we have $yQ>K'/2$. Here the budget is $32Y'$ with $Y'=2^{l+g}/K'$. The expansion $n=yJ+vJ'$ has ten shifted $Q,F$ terms in each of $J,J'$. If $2^{d'}vQ\ge K'$, the ten $y$ terms each cost at most $2Y'$ and the ten $v$ terms at most $Y'$, sufficient. Otherwise $2^{d'}vQ<K'$. Subtract $tQ<K'$ from $UQ>(2-2^{-h})K$ to obtain $(2y+v)Q>(2-2^{-h}-2^{-d})K'$. Thus

$$
          \frac{y}{2^{d'}v}>
                1-2^{-h-1}-2^{-d-1}-2^{-d'-1}.
$$

In particular if $d'\ge2$, the strict ratio is again greater than $5/8$, and after the first step at most one can fail to double on the way from $v$ to $y$. If the sum of the three inverse powers $2^{-h},2^{-d},2^{-d'}$ is at most $1/2$, each step after the first must double. Iteration would need to control the accumulating inverse powers, so this second application alone does not prove termination.

**Controls and limits.** The [arithmetic check](prefix_reduction_check.py) runs the two estimates on 197,208 parameter rows over length-six numerical prefixes. It finds 194,755 covered by the first estimate, 2,124 by the second, and 329 requiring another argument. The exact growth and deviation inequalities are checked on every one of those 329. This finite enumeration is a check on the inequalities, not a search for counterexamples. A separate genuine two-hole control has the prefix $1,2,4,5,8,13,26,52,104,208,213$ with $8=4+4$, $13=8+5$, $213=208+5$. Take $w=213,t=26,e=3,h=2,m=5,F=Q=1$ (end at $V$). At $n=1052911$ the old carry tests for the contributions $us$ and $tC$ both miss. Here $K=256$, $Ss=127215<131072$, so the first estimate misses. But $2^dtQ=416\ge256$, so the ten shifted terms cost at most 60 against an allowance of 64. With this same prefix followed by $421=213+208$ and $842=421+421$, choose $t=213$, $w=842$, $e=3,h=2,m=7,F=Q=1$. At $n=17634023$ the first two sufficient estimates in this note miss. The prefix has exactly the close-operand shape permitted by the lemma. Neither example makes an optimality claim.

**Paired descent, 8 December 2026.** The [two-input proof and handoff](two-live-values.md) now cover every normalized one-addition suffix with at least two doublings between the last hole and the first reuse of the saved value, for arbitrary prefix length. The residual case has one such doubling, a narrow binade range, and a first nonstar step that skips exactly one entry.
