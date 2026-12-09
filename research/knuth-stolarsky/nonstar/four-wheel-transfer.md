# A noninterval gadget for a four-crossing tail

Research note, 8 December 2026. The computer-assisted input is the weighted interval proof draft and its finite checker. The transfer below is conditional on that proof, including its finite inequalities. It introduces no bound on the length of the star prefix or on either trailing doubling run.

## Statement

Let a star addition chain end at $u$ after $L_0$ additions. For $e,D\ge1$, put $P=2^e u$. Form $b=P+u$, $2P$, $4P$, and $T=4P+b$, then double $T$ a further $D$ times and add $b$. The resulting endpoint and construction length are

$$
 n=u\{2^{D+e+2}+(2^D+1)(2^e+1)\},\qquad L=L_0+D+e+5.
$$

Then $\nu(n)\le2^{L-\lfloor\log_2 n\rfloor}$. This closes the entire $q=2$ pure tail of the [five-crossing note](five-crossings.md). The exponent is the small-step count of this construction. It equals the optimal small-step count if this construction is shortest.

## Transfer lemma

Let $W$ be the wheel consisting of a chordless four-cycle and one vertex adjacent to every vertex of the cycle. Let $G$ be the disjoint union of any interval graph $I$ and any induced subgraph $F$ of $W$. Give every vertex an arbitrary nonnegative integer weight. Write $P(G)=\sum_J 2^{-w(J)}$, with $J$ ranging over all independent sets including the empty set. Then

$$
 \nu(P(G))\le 2^{|G|-\lfloor\log_2 P(G)\rfloor}.
$$

Here the binary population of a dyadic rational uses its terminating expansion. The proof uses the following steps of the [original argument](../star/proof.md). Line references describe that local version.

1. **Least counterexample and essentiality (lines 21–25).** Induced subgraphs, vertex deletions and links remain in the class. If deleting $v$ retains the binade $c$, its link loses at most one binade per deleted neighbor, since all activities are at most one. Applying minimality to deletion and link bounds each population by $2^{|G|-1-c}$, a contradiction. Monotonicity gives $P(G')<2^c$ for every proper induced subgraph. Removing a simplicial zero and increasing its neighbors' weights by one also stays in the class and exactly halves $P$. If all weights are zero and $I$ is nonempty, use an interval ending first for this reduction. If $I$ is empty in the all-zero case, direct counts suffice. For $0,1,2,3,4,5$ vertices respectively, the possible numbers of independent sets of an induced wheel subgraph are $\{1\},\{2\},\{3,4\},\{4,5\},\{6,7\},\{8\}$. The [local checker](check_four_wheel.py) enumerates all 32 vertex subsets. Each satisfies the bound. Hence a least counterexample has a genuine positive vertex.

2. **Zero decomposition (lines 27–43).** In the graph $H$ induced by the zeros, maximize the number of isolated vertices of $H-S$ minus $2|S|$, then minimize $|S|$. The optimization is additive over disjoint components. On the wheel part choose $S_F=\varnothing$. Any nonempty removal leaves at most two isolated wheel vertices since $\alpha(F)\le2$, so its objective is at most zero, and the empty removal has nonnegative objective. Thus all wheel zeros are either ordinary isolated anchors $Z$ or belong to the residual zero graph $R$. No ordinary anchor meets $R$. The spanning factor of $R$ by edges and three-vertex paths follows by the same deletion criterion as in the source. The independent-set bound $H_r$ and the conditional expansion by positive choices are unchanged.

3. **Grades (lines 35–65).** For $i\in U=V\setminus(Z\cup R)$, let $d_i=|N_Z(i)|$ and $g_i=w_i+\max(0,d_i-1)$. The necessary incidence inequality for every independent $J\subseteq U$ is $|N_Z(J)|\ge\sum_{i\in J}\max(0,d_i-1)$. The interval component supplies its original inequality. On the wheel side there are at most two ordinary anchors and at most two members of $J$. When the right side is two, both members see both anchors. When it is one, a member sees both. If all degrees are zero or one, the right side vanishes, including the case of two vertices sharing their only anchor. Disjointness adds the two component inequalities. Every wheel vertex of $U$ has positive weight since $S_F$ is empty. Thus the lower bounds on the grades and the grade-one restriction used in $2$–$3$ also hold. The conditional denominator and multiplicity estimates in $3$ only use the numbers of touched anchors, weights and the spanning factor. Equations $2$–$3$ supply exactly the same numerical rectangle and 64 candidate parameter pairs.

4. **Containment and propagation (lines 67–109).** Perform the containment absorption on $I$ alone. This preserves every conditional sum, including sums after deleting any positive subset. Every member of $S$ is on the interval side and becomes positive as in the original proof. Every wheel positive was already positive and meets at most two ordinary anchors. In the resulting graph every proper positive prefix has normalized mass less than its threshold by essentiality. The denominator/deficit estimate, suffix product, two-anchor overlap bound and lattice estimate at the final positive in $4$–$5$ require only these properties. In particular two different positives may share **both** anchors in the last pair; the original proof explicitly permits $d=2$. There is no change to the propagation argument.

5. **Finite verification (lines 111–143).** The light-weight estimates $6$–$7$, bounds beyond rank twelve, tests for an endpoint or a suffix, and the scalar enumeration depend only on weights, residual multiplicities, and at most two touched ordinary anchors per positive. The exact layout stage enumerates every spanning factor of $R$ with possible extra edges, arbitrary positive conflicts, arbitrary neighborhoods in $R$, and every choice of at most two ordinary anchors per positive. These hypotheses include all wheel configurations left by the reduction. See [the source of the unchanged verifier](../star/check_interval.py), particularly `canonical_candidate` at line 30, `scalar_stage` at 50, `residual_tables` at 125 and `check_trace` at 165. It closes all 27 exact traces from 392,984 light spectra. This contradicts the existence of a least counterexample and proves the transfer.

## Recovering the endpoint

Choose opposite rim vertices for two weight-zero anchors and the other two for positive leaves of weights $e,D$. Give the hub weight zero. With no hub or positive leaf selected the anchors have four choices. Selecting the hub gives one choice. A nonempty subset of positive leaves excludes the anchors and the hub. Consequently

$$
 P(W)=4+(1+2^{-e})(1+2^{-D}).
$$

Write $u=2^{d_0}P(I)$ via the star prefix's disjoint minor-jump intervals. It has $|I|=L_0-d_0$. Independence across components gives $n=2^{d_0+D+e}P(I\sqcup W)$. Since $|I\sqcup W|=L_0-d_0+5$, the bound of the lemma is exactly $2^{L-\lfloor\log_2 n\rfloor}$.

For an example outside the former pure-tail carry and multiplier tests, take $u=3\cdot17\cdot513\cdot4097=107189811$, $e=7,D=10$. A star prefix is obtained by concatenating the four multiplication chains for $2^j+1$, with $j=1,4,9,12$. Its exponent budget at $u$ is $V=16$, while $q+\max(e,D)+1=13$. The result $n=70371504389043$ has binade 46 and 18 ones. The projected endpoint has binade 45, and the population of the omitted part is 18 against a guaranteed carry distance of 10. The local checker reproduces these values. The theorem addresses the whole family irrespective of the actual population of an individual endpoint.
