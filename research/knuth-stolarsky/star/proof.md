# A computer-assisted construction bound for star addition chains

Manuscript of 8 December 2026. On 9 December the [Lean formalization](../lean/README.md) verified the weighted ordinary interval-graph inequality and its consequence for every star chain. The Python companion [check_interval.py](check_interval.py) independently evaluates finite inequalities. Run it with Python 3.10 or later and assertions enabled. Its input is empty.

## Statement and reduction to intervals

For a finite interval graph with nonnegative integer vertex weights define

\[
 P(G)=\sum_{J\text{ independent}}2^{-w(J)},\qquad c=\lfloor\log_2 P(G)\rfloor,\qquad f=|V(G)|.
\]

Write $v$ for the population of the finite binary expansion, unchanged by multiplying by a power of two. The claim proved below is

\[
                       v(P(G))\le 2^{f-c}.                                            \tag{1}
\]

Use finite closed intervals on integer sites, replacing endpoints by distinct sites if necessary while preserving intersections. For a star chain let $d$ be its number of doublings and $f$ its number of nondoubling steps. To $a_i=a_{i-1}+a_j$, $j<i-1$, associate the sites $j+1,\ldots,i$ and weight equal to the number of doubling steps among those sites. A backward path traversing the minor edge $i\to j$ skips just those sites. The chosen minor intervals are disjoint, and conversely each disjoint family determines one backward path when doublings are counted with multiplicity. Its contribution to the final number $n$ is $2^{d-w(J)}$. Hence $n=2^dP(G)$, and $f-c=d+f-\lfloor\log_2 n\rfloor$ is the small-step count of this particular construction. In particular (1) proves the usual endpoint inequality when a shortest chain for the endpoint is a star chain. No assertion about shortest nonstar constructions follows.

## A least counterexample and its zero intervals

Suppose (1) fails and choose a weighted interval graph of smallest order where it fails. Put $K_0=2^c$. If $P(G-v)\ge K_0$, this deletion has binade $c$. If $v$ has degree $d_v$, deleting its neighbors from $G-v$ divides the mass by at most $2^{d_v}$, by projecting independent sets and using activities at most one. Thus the link $G-N[v]$ has binade at least $c-d_v$. Both smaller graphs satisfy (1). In $P(G)=P(G-v)+2^{-w_v}P(G-N[v])$, each term has population at most $2^{f-1-c}$. This excludes a violation. Therefore every proper induced subgraph has mass below $K_0$.

If a weight-zero vertex has a clique of neighbors, delete it and increase each neighbor's weight by one. An independent set of the remaining graph uses either no neighbor, in which case it had two choices for the deleted vertex, or exactly one neighbor, in which case its new activity is half its original activity. The new whole mass is exactly half the old, and the budget in (1) is preserved. Thus no such zero occurs in the least example. A nonempty all-zero interval graph has a simplicial zero, since all neighbors of an interval ending first contain its last site. The empty graph satisfies (1). It follows that the least example has at least one true positive.

Let $H$ be the graph induced by the zero vertices. Choose $S$ maximizing $\operatorname{iso}(H-S)-2|S|$, breaking ties by smallest $|S|$. Write $Z$ for the isolated vertices of $H-S$, $R$ for the remaining vertices, and $m=|Z|$, $r=|R|$, $C=c-m$. There are no $Z$–$R$ edges and the anchors $Z$ are pairwise disjoint. In particular $C\ge0$. For each nonempty $T\subseteq S$ there are at least $2|T|+1$ neighbors in $Z$, as restoring $T$ destroys at most $|N_Z(T)|$ isolated vertices and saves $2|T|$ in the objective. For each $B\subseteq R$, optimality applied to $S\cup B$ gives $\operatorname{iso}(R-B)\le 2|B|$. The star-factor theorem of Amahashi and Kano now gives $R$ a spanning factor of edges and three-vertex paths. This uses the criterion for a $\{K_{1,1},K_{1,2}\}$-factor, with every subset $B$ allowed. [Amahashi and Kano (1982)](https://doi.org/10.1016/0012-365X(82)90048-6)

In particular $r\ne1$. Write $i(F)$ for the number of independent sets, including the empty set. For every induced subgraph of $R$,

\[
i(F)\le i(R)\le H_r=\begin{cases}3^{r/2}&r\text{ even},\\5\,3^{(r-3)/2}&r\text{ odd},\end{cases}\qquad H_0=1.
\]

Indeed each edge permits three choices and each three-vertex path five, and two paths have lower product than three edges. Set $h=\log_2 H_r\le (\log_2 3)r/2<4r/5$ for $r>0$.

## An absolute finite set of binades

Put $U=V(G)\setminus(Z\cup R)$, $u=|U|$. For $i\in U$ let $d_i=|N_Z(i)|$ and $g_i=w_i+\max(0,d_i-1)$. Each grade is positive, because each zero in $S$ meets at least three anchors. Grade one requires $w_i=1$ and $d_i\le1$. Conditioning on any independent $J\subseteq U$ gives the exact identity

\[
 P(G)/2^m=\sum_J i(R-N_R(J))2^{-w(J)-|N_Z(J)|}.
\]

For disjoint intervals of $J$ in left-to-right order, an interval with a neighbor in $Z$ shares at most one of those anchors with all preceding intervals together. Every such shared anchor contains the first site of the present interval and anchors are disjoint. Hence $w(J)+|N_Z(J)|\ge\sum_{i\in J}g_i$ and

\[
                 2^C\le H_r\prod_{i\in U}(1+2^{-g_i}).                       \tag{2}
\]

Let $d_j^*$ count the grades at most $j$. Fix any $n\le d_j^*$ of these vertices, then fix a choice of all other members of $U$. After factoring the binary shift belonging to that outside choice, the remaining sum has denominator dividing $2^{\sum(w_i+d_i)}$ over the $n$ fixed positions. Its integer numerator is at most $H_r\prod 2^{d_i}(2^{w_i}+1)\le H_r F_j^n$, where $F_1=6$ and $F_j=2^{j+2}$ for $j\ge2$. Here we permit all subsets of the $n$ positions and drop all their anchor penalties in the numerator bound. A nonnegative integer at most $B$ has at most $\lfloor\log_2(B+1)\rfloor$ ones. There are at most $2^{u-n}$ outside choices, whereas the budget is $2^{u+r-C}$. A violation therefore requires

\[
             2^{n+r-C}<\lfloor\log_2(H_r F_j^n+1)\rfloor\quad(0\le n\le d_j^*).   \tag{3}
\]

Let $n\ge2$ be the first integer with $2^{n+r-C}\ge h+1+3n$, and put $k=n-1$. Equation (3) implies $d_j^*\le n+j-2$ for every $j\ge1$. Indeed $h+1+(j+2)t$ upper-bounds its right side, and failure at $(j,t)=(1,n)$ persists at $(j+1,t+1)$ because $(j+3)(t+1)\le2(j+2)t$ for $j\ge1,t\ge2$. The rank bounds are dominated by $k$ units followed by one occurrence of each grade $2,3,\ldots$. As the factors in (2) decrease with grade,

\[
 C\le h+\alpha k+\beta,\qquad \alpha=\log_2(3/2)<3/5,\quad \beta=1/(2\ln2)<3/4.
\]

For $k\ge2$, failure of the defining inequality at $k$ gives $(r-h)+(1-\alpha)k<\log_2(1+h+3k)+\beta$. Thus $T=r+2k$ satisfies $T/5<\log_2(1+1.5T)+3/4$. At $T=32$ the reverse holds by $2^{113}>49^{20}$, and the left side grows faster thereafter. For $k=1$, use (3) at zero and the bound on $C$ to obtain $r/5<\log_2(1+r)+27/20$. At $r=32$ this fails by $2^{101}>33^{20}$ and the left side again grows faster thereafter. Consequently $r\le31$, $k\le15$, $C\le26$, and $d_j^*\le j+14$.

For each pair in this rectangle the verifier uses (3) for $j=1,\ldots,48$. The predecessor of the first failing $n$ bounds $d_j^*$. The bounds are nondecreasing and give the maximal finite product in (2) by filling each available rank as early as possible. The natural logarithm of the omitted product is bounded above by $\sum_{j>48}(j+14)2^{-j}=64/2^{48}$. For $0\le x<1$, $\exp(x)\le1/(1-x)$. All these finite comparisons use rational arithmetic. They leave 64 pairs, with $r\le15$, $C\le13$, and $C-r\le6$.

## Absorbing containment and retaining the residual zero graph

For every vertex of $U$ remove its incidences to anchors it entirely contains and add their number to its weight. For a fixed independent $J\subseteq U$ a removed incidence at a selected vertex charges an anchor touched by that vertex alone. Any other interval touching the anchor would intersect the selected vertex. Therefore $w(J)+|N_Z(J)|$ is unchanged, even when all removals are made simultaneously. This remains true after deleting any subset of $U$. No edges within $U$, between $U$ and $R$, or inside $R$ change. An interval meeting disjoint anchors can meet at most two which it does not contain, since each such anchor contains one of its endpoints. Each original $s\in S$ contains a middle anchor among its at least three, so now has positive weight. The new graph may fail to be an interval graph. Only the following discrete properties will be used from now on.

There are $p=u\ge1$ positive vertices, independent ordinary zero anchors $Z$ meeting no residual zero, and $r$ other zeros carrying the graph $R$. Each positive meets at most two ordinary anchors. All other incidences and all positive conflict edges are permitted. The normalized mass $Y=P/2^m$ still has the displayed conditional expansion with the new weights and anchor sets. Put $K=2^C$ and $A=2^{r-C}$. The target is $v(Y)\le 2^p A$. Each proper prefix of positives has normalized mass $Y_T<K$, including the empty prefix. In particular $M=i(R)\le \bar M=\min(H_r,K-1)$; $p\ge1$ is needed here. The residual vertices stay in every prefix, even when some are isolated.

## Propagation from a proper subset

For any positive subset $T$ define $Y_T$ to be the normalized mass with exactly those positives available and all zeros retained. Put $E_T=C+w(T)+|N_Z(T)|$. We prove that a proper subset of $t$ positives rules out a violation whenever

\[
                    6\le E_T\le 2^{t+1} A.                                      \tag{4}
\]

The prefix mass has denominator dividing $2^{E_T-C}$ by the conditional expansion. Essentiality makes $Y_T\le K(1-2^{-E_T})$. Order the suffix positives and assign each as-yet untouched ordinary anchor to its first neighbor in that order; anchors without any neighbor can simply be ignored. Write $\sigma_i=w_i+\beta_i$, where $\beta_i$ counts its newly touched anchors. For any prefix and its suffix,

\[
          K\le Y\le Y_T\prod_{i\text{ in suffix}}(1+2^{-\sigma_i}).                \tag{5}
\]

To see this, keep the entire induced prefix including $R$ and the anchors it touches, and drop all constraints involving suffix positives except the exclusions with their assigned ordinary anchors. In the normalized mass each such block contributes $1+2^{-\sigma_i}$. The other ordinary anchors were free in the induced prefix. Applying the same argument to any partial suffix gives the one-step mass upper bounds used by the checker.

Order suffix vertices by raw weight except that their last two may be exchanged. Just before that pair is added, let $d\le2$ be the number of untouched anchors they share and let $a\le b$ be their respective raw weights plus their private untouched anchor counts. Put the vertex with $a$ first. Their shifted weights are $a+d,b$. Every earlier suffix raw weight was at most either final raw weight. Since every shift increases raw weight by at most two, one has $\sigma_i\le\sigma_j+2$ whenever suffix index $i<j$. This order is fixed throughout propagation.

Suppose $q+1$ suffix vertices remain with $q\ge2$, at a current prefix exponent $E\ge6$. Write $S_h$ for the first $h$ chronological shifts and their sum, using $S_h$ below for the sum; let $S'_h$ be the sum of the $h$ smallest of the first $q$ shifts. Suppose that $S_h>(2^h-1)E$ for all $h\le q$. Then $S'_h>(2^h-1)E$ for all $h$ as well. Otherwise take such an $h<q$ with $S'_h\le(2^h-1)E<S_h$. Pair the displaced early entries with cheaper late ones. The inversion bound gives $S_h\le S'_h+2h$. At least one later entry is strictly cheaper than some of the first $h$. Hence $\sigma_{h+1}\le\max_{i\le h}\sigma_i+2\le\sigma_h+4$. If $h=1$, $\sigma_1\le E+2$, $\sigma_2\le\sigma_1+2$, so $S_2\le2E+6\le3E$. If $h\ge2$, the strict lower bound on $S_{h-1}$ gives

\[
 \sigma_h\le 2^{h-1}E+2h-1,\qquad S_{h+1}\le(2^h-1)E+2^{h-1}E+4h+3\le(2^{h+1}-1)E,
\]

because $4h+3\le2^{h-1}E$ for $h\ge2$, $E\ge6$. Both cases contradict the supposition.

Consequently the sorted first $q$ shifts have all partial sums at least those of the list $E+1,2E,4E,\ldots,2^{q-1}E$. For $\phi(x)=\ln(1+2^{-x})$, the sum of $\phi$ on the first list is no larger than on the second. For completeness, if a sorted list $x$ has prefix sums $S_j$, then $\sum_i(t-x_i)_+=\max_j(jt-S_j)$, including $j=0$. Integrate the resulting comparison against $\phi''(t)\ge0$ and use $\phi(x)=\int_x^\infty(t-x)\phi''(t)dt$. If the final shift is at least $E+2$, its $\phi$ is at most $\phi(E)-\phi(E+1)$. The product in (5) is now bounded by $\prod_{j=0}^{q-1}(1+2^{-2^j E})<1/(1-2^{-E})$, contradicting (5) and the prefix deficit. If the final shift is at most $E+1$, all earlier ones are at most $E+3$, contradicting $S_2>3E$. Some $1\le h\le q$ therefore satisfies $E+S_h\le2^hE$.

When two positives remain, retain their common zero constraints as well. Dropping all other links to earlier vertices bounds $Y/Y_T$ by $1+2^{-d}(2^{-a}+2^{-b}+2^{-a-b})$. If $a+d>E$, put $x=2^{-E}$. The bound is at most $1+x+2^{d-2}x^2\le1+x+x^2$, inconsistent with $(1-x)(1+x+x^2)<1$. Thus $a+d\le E$ and the penultimate exponent is at most $2E$. Together these moves carry (4) to $E_{p-1}\le 2^p A$.

Here is the terminal step, valid in any order and even without (4). Put $S$ equal to the total raw weight of the first $p-1$ positives, $w$ the final weight, and $D$ the ordinary anchors touched by that prefix. In the unnormalized prefix mass, remove the $m-|D|$ free ordinary zeros and call the result $Y^\circ$. Then $2^S Y^\circ$ is an integer strictly below $2^{S+c-(m-|D|)}=2^{E_{p-1}}$. All ordinary zeros that have no neighbor may first be discarded without changing $C$ or the budget. Thus every remaining free ordinary zero is adjacent to the final positive. Its link has mass at most $Y^\circ$. Consequently

\[
       0\le 2^{S+w}(P-2^c)\le -1+2^S Y^\circ\le 2^{E_{p-1}}-2.
\]

The deficit term is at most $-1$ on this integer lattice, by essentiality. The excess has at most $E_{p-1}-1$ ones, whence $v(P)\le E_{p-1}$. If any ordinary anchors became globally isolated after containment absorption, deleting them first here is legitimate: $P$ and $2^c$ divide by the same power of two, $m$ drops by the same amount, and every normalized prefix mass stays unchanged. This proves (4).

## Exhausting the spectra and the graphs

Fix $t>0$ light positives and fix a choice of all other positives. Factoring the common power of two for the outside choice leaves a number whose denominator divides $2^{W+D}$, where $W$ is their total raw weight and $D$ the total number of distinct ordinary anchors they touch. The numerator is at most

\[
                   B=\bar M\,2^D\prod_{i=1}^t(2^{w_i}+1).                   \tag{6}
\]

Indeed residual multiplicities on further restricting $R$ are bounded by $i(R)\le\bar M$, and summing all subsets gives the product, even if there are positive conflicts. Any outside assignment thus gives at most $\lfloor\log_2(B+1)\rfloor$ bits, and there are at most $2^{p-t}$ assignments. A necessary condition for a violation is $2^t A<\lfloor\log_2(B+1)\rfloor$. Initially take $D\le2t$. Since the unscaled conditional mass is strictly less than $\bar M 2^t$, its integer numerator uses at most $W+3t+\ell$ bits, $\ell=\lceil\log_2\bar M\rceil$. Thus the sorted weights obey

\[
             w_t\ge b(t)=\max\{1,\lfloor(2^t A-\ell)/t\rfloor-2\}.               \tag{7}
\]

Keep the $q$ positive weights at most seven. The first $t$ with $b(t)>7$ bounds $q$ by $t-1$. All remaining weights satisfy both (7) and the cutoff eight. The verifier bounds the product of the omitted raw factors by multiplying the factors through rank 12, then using $1/(1-2^{1-b(13)})$. Indeed $b(13+j)\ge b(13)+j$ for $j\ge0$ on all 64 rows. To check the growth, the unfloored quotient in (7) has forward increment $((t-1)2^{t+r-C}+\ell)/(t(t+1))\ge1$ for $t\ge13$, since $C-r\le6$ and $(t-1)2^{t-6}\ge t(t+1)$. At these ranks the floor dominates the outer maximum. If $q\ge13$, redundantly bounding the entire rank-13 tail is still safe. On all rows $2^{1-b(13)}<1$.

Enumerate every sorted list of $q$ weights from $1,\ldots,7$. The first stage uses (6), (7), the product bound, and (4). At position $i$ enumerate $\beta_i\in\{0,1,2\}$, the number of newly touched ordinary anchors. Now $D_t=\sum_{i\le t}\beta_i$ is the exact distinct count in (6) for that prefix. If $U_t$ upper-bounds the mass of a proper prefix, (5) gives the next upper bound

\[
   U_{t+1}=\min(U_t,K-2^{C-E_t})(1+2^{-w_{t+1}-\beta_{t+1}}),\qquad U_0=\bar M.
\]

The remaining raw factors and the omitted tail bound suffice for a mass rejection. A seed at $t<q$ is proper. When $q=0$ it is proper as well since $p\ge1$. A seed containing every light vertex rules out $p>q$; if $p=q$ remains possible, apply the terminal bound $E_{q-1}$ or use the integer excess above the threshold. That excess at scale $2^{E_q-C}$ is at most $\lfloor(U_q-K)2^{E_q-C}\rfloor$, and one additional leading bit suffices.

Only the following scalar traces reach the exact stage; a trace records the sorted weights and the successive $\beta_i$.

| $(r,C)$ | $(0,1)$ | $(0,2)$ | $(2,2)$ | $(2,3)$ | $(3,3)$ | $(4,3)$ | $(4,4)$ | $(5,4)$ | $(6,5)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Traces | 10 | 1 | 7 | 1 | 2 | 2 | 1 | 2 | 1 |

For these traces enumerate $R$ by all possible spanning factors in standard labels and every choice of additional edges. In particular $r=6$ allows three edges **and** two three-vertex paths; both are included. For each resulting graph tabulate $i(R-B)$ for every subset $B$ by the deletion–link recurrence. Build each possible light prefix by adding $\beta_i$ brand-new anchor labels, an arbitrary subset of already touched anchors of size at most $2-\beta_i$, any conflicts with earlier positives, and any set of neighbors in $R$. New anchor labels can be assigned consecutively upon their first occurrence. Distinct orderings of equal-weight vertices and all actual graphs are covered by this labeled extension, even though the code also allows noninterval configurations. Compute the exact normalized prefix mass by the conditional formula. A prefix reaching $K$ must be the full graph and is checked directly. Below $K$ a valid seed settles any continuation; if there is no continuation the binade cannot be $C$. Otherwise a suffix product proves the mass too small or enumeration continues. The program fails on any unclosed endpoint or possible suffix. Its independent-set and dyadic calculations are exact.

The verifier tests 392,984 light spectra across the 64 parameter pairs, followed by all layouts of the 27 scalar traces above. It finds no remaining case. Thus a least violating weighted interval graph cannot exist, proving (1) and the stated star-chain consequence, subject to independent checking of this computer-assisted proof.
