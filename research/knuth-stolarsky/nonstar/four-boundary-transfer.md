# Four crossings with two exposed boundary intervals

**Theorem.** Use the [right-suffix normal form](four-right-normal.md), absorbing its interior ordinary jump first if necessary. Build a star prefix to $u$. Either put $U=u$, or take one more nondoubling star step $U=u+w$ using an earlier value $w<u$. Double $e$ times to $P=2^eU$, form $b=P+u$, then form $2P$ and double to $Z=2^qP$. Form $T=Z+b$, double $D$ times to $X=2^DT$, and form $V=X+b$. Allow an arbitrary star suffix from $V$. Its first step may instead be $V+X$, after which any step may use $V$ or any later entry with the usual star rule. If $q\ge2$, $e,D>q$, and $\min(e,D)\ge4$, the endpoint satisfies $\nu(n)\le2^{L-\lambda(n)}$, where $L$ is the length of this construction.

This result includes simultaneously an addition before the first doubling run and a suffix that reuses both boundary values. It uses the computer-assisted [weighted interval proof](../star/proof.md) and [its finite verifier](../star/check_interval.py), subject to independent review. The [pure-tail argument](four-prerequisite-transfer.md) handles the case without either exceptional boundary over additional spacings. Here the proof checks the changes needed when a child in the prerequisite rule also has an ordinary graph neighbor.

## Identifying the endpoint

Let $I$ be the star interval graph through $U$, $d_0$ its number of chronological doublings, and $A=P(I)=U/2^{d_0}$. For the optional addition to $U$, denote its minor interval by $E_L$. Forbidding that interval takes the major edge and gives $A_0=P(I-E_L)=u/2^{d_0}$. Its final site is strictly to the right of every other interval's last site. When there is no such step, set $A_0=A$.

Use $s$ for the index of $V$ and $G$ for the minor intervals of the suffix after $s$, including $E_R=(s-1,s+1]$ if the first step uses $X$. That interval's first site $s$ lies strictly to the left of every other suffix interval's first site. It has weight zero. Write $d_R$ for the number of chronological doublings after $s$, $B=P(G)$, and $B_0=P(G-E_R)$, with $B_0=B$ when the exceptional step is absent.

Regard the suffix as a linear expression $n=FV+HX$. Evaluating at $V=X=1$ gives $F+H=2^{d_R} B$, by the backward path count. Evaluating at $V=1,X=0$ removes exactly the paths selecting $E_R$, giving $F=2^{d_R}B_0$. In particular this argument allows arbitrarily many later references to $V$. Substitute $V=X+b$, $X=2^D(Z+b)$, $Z=2^qP$. With $c=2^{-q},x=2^{-e},y=2^{-D}$, it gives

$$
 n=2^{d_0+d_R+e+q+D}\,\mathcal P,\qquad
 \mathcal P=AB+c(A+xA_0)(B+yB_0).
$$

If $h=|I|+|G|$, the length is $L=d_0+d_R+e+q+D+h+3$. It remains to prove $\nu(\mathcal P)\le 2^{h+3-\lambda(\mathcal P)}$.

## The graph with a prerequisite

Permit arbitrary nonnegative integer weights on the two base interval graphs. Each graph has at most one distinguished interval $E$ with a uniquely exposed extreme site as above. Interval representations may be separated and reflected. Introduce three positive positions, a root of weight $q$ and children of weights $e,D$. Choosing either child requires the root. Each child is incompatible only with its own distinguished interval when present. Thus the allowed mass is exactly $\mathcal P$. The *ordinary* conflict graph, before imposing the prerequisite, is an interval graph: put a child interval at the private extreme site of its distinguished vertex, or isolate it if the vertex is absent. The root is isolated. This construction survives ordinary vertex deletion. Deleting the distinguished interval simply isolates its child.

We need two ordinary interval representations. With a root of activity $c$ and just one child of activity $y$, introduce adjacent alternatives of activities $c,cy$; only the second can see the distinguished interval. If the distinguished vertex starts at a private extreme site $m$, put the second alternative on $[m-2,m]$ and the first at $m-2$, outside the base component. Reflection handles a rightmost site. If the distinguished vertex is absent, use an isolated clique of order two. With the root *already selected*, the one remaining child is simply an optional pendant at the private site. These are ordinary interval graphs of the stated orders.

### Essentiality

Choose a counterexample minimizing the number $h$ of base vertices, allowing every admissible choice of weights and boundaries. Put $k=\lambda(\mathcal P)$. We claim every proper restriction of available positions has mass below $2^k$.

Forbidding the left child gives $B_-=A[(1+c)B+cyB_0]$, an ordinary interval graph with $h+2$ vertices by the adjacent-alternative construction. The complementary mass is $cxJ$, where $J=A_0(B+yB_0)$ is an ordinary interval graph on $h-\delta+1$ vertices, with $\delta=1$ when the left distinguished interval exists and zero otherwise. Direct deletion of one ordinary interval divides its mass by at most two, so

$$
 \frac{B_-}{J}=\frac{A}{A_0}\left(\frac{B}{B+yB_0}+c\right)\le2^{\delta+1}.
$$

If $B_-\ge2^k$, the two ordinary interval bounds cost at most $2^{h+2-k}$ each, a contradiction. Interchange left and right to forbid the other child. Forbidding the root gives a subfamily of either child restriction.

For an ordinary vertex $v$, let $a$ count its ordinary neighbors and let $j\in\{0,1\}$ count its adjacent children. The deletion is in the same class with one fewer ordinary vertex. In the selected-$v$ branch remove $v$, its $a$ base neighbors, and the $j$ incompatible children. For $j=0$ this link is a smaller member of the same class. For $j=1$ its remaining special symbols have the ordinary two-alternative representation just proved. In either case the link, up to the activity of $v$, has a valid bound with $h+2-a-j$ positions. Its mass is at least the deletion mass divided by $2^{a+j}$: project a deletion choice by discarding these neighbors. Discarding a child preserves its prerequisite, and the root is never among the discarded positions. The total extension factor is at most two for each lost position. If the deletion kept binade $k$, its bound and the link bound would both cost at most $2^{h+2-k}$. This proves the claim by monotonicity.

A simplicial ordinary zero in the ordinary conflict graph can be removed with a unit increment on every neighbor. For each allowed choice on the other vertices, the deleted zero had either two compatible choices, or one if a neighbor was selected. The transformed total mass is exactly half the original, preserving its population budget at one fewer vertex. If the increment is on a child, its weight stays greater than $q$; the root cannot be a neighbor. A distinguished zero removed this way leaves its child isolated. Minimality therefore also excludes this reduction.

### Passing through the finite verifier

Apply the zero decomposition, grade estimate, and containment absorption of the interval proof to the ordinary interval representation. The zeros are ordinary vertices. Every permitted positive choice is an independent choice there, so its anchor incidence satisfies the same grade inequality. Conditioning the two scalar numerator estimates on arbitrary fixed positions may forbid additional choices; it preserves the denominator bounds and cannot increase the numerator upper bounds. Absorption preserves each permitted conditional contribution as in the source, including on restriction. It can increase a child's raw weight but cannot decrease it. The root stays isolated. At this stage the source proof only needs the normalized incidence data and proper-prefix essentiality; no exposed-end representation after absorption is required.

For the extension product, the prefix must be closed under prerequisites. In nondecreasing raw weight the root precedes both children. The propagation proof may interchange its last two positions by raw weight plus the number of private untouched anchors. In a root–child pair the root adds zero private anchors and the child's count is nonnegative, so their order survives. Every projection to a prefix in this argument is therefore admissible. The usual suffix product and final two-position upper bound follow by dropping additional restrictions. For the terminal lattice bound, deleting the final position from a choice that selects it again leaves an allowed prefix choice; the same comparison applies after removing its free ordinary anchors. The change to the scalar clipping, rank and seed calculations is consequently zero.

The original scalar stage has 27 traces reaching its exact graph check. The largest raw weight on these traces is three; the frequency of maximum weights $1,2,3$ is respectively $17,3,7$. Both children have raw weight greater than three even after absorption. Hence no surviving exact light prefix contains a child. The root if present is an ordinary isolated positive on that prefix; the base graph is represented among the ordinary layouts already enumerated by the source. Its exact prefix mass is unchanged by the prerequisite rule. The remaining suffix upper bounds and seeds just proved still apply, so the original finite contradiction excludes a counterexample. This proves the theorem.

## Equal weights and light children

The additional [finite check for light children](four-light-child.md) extends this boundary theorem to $q\ge2$ and $e,D\ge q$, including ties. The heavy case above is independent of this extra check. With a tie in the initial raw order, put the root before both children. In the final pair the root has zero private untouched anchors, so it can still go first if a child's adjusted weight ties it. The deletion estimates, simplicial reduction, incidence bounds, clipping and propagation through ordered prefixes are then the same. A child can now enter one of the surviving exact traces. The supplementary trace check uses the root order and the fact that a child can introduce at most one ordinary anchor. It leaves two traces, each with only one of the two children on the light list. Both are proper prefixes satisfying the propagation seed. The [proof and checks](four-light-child.md) settle them without enumerating any additional graph layouts.

The [boundary checks](check_four_boundary.py) independently count suffix paths, verify both endpoint factors and the child-deletion identities, test ordinary deletion/link estimates including child neighbors, and reproduce the exposed-end interval representations on finite controls. The all-length implication uses the proof and its cited finite certificate.
