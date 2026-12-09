# Five crossings at a missing predecessor

Research note, 8 December 2026. This extends the [previous non-star calculation](six-crossings.md). Its analytic input is the [weighted interval theorem in the star-chain proof draft](../star/proof.md). That theorem is computer-assisted and awaits external review. The new five-crossing argument below works at every length and introduces no finite cutoff. For an individual chain, the claimed exponent uses its actual length. Only a shortest construction gives the exponent involving the optimal length.

## The result

Fix the two parents at each step of a strictly increasing addition chain of length $L$ ending at $n$. Assume every vertex is used, directly or indirectly, for $n$. Suppose exactly one step, at index $t$, fails to use its immediate predecessor. Write $b=a_{t-1}$. A jump from $i$ back to a parent $j<i-1$ crosses $t$ when $j<t\le i$. Count parent occurrences, including both copies when the parents at $t$ coincide.

**Theorem.** If exactly five jumps cross $t$, then $\nu(n)\le 2^{L-\lambda(n)}$, conditional on the interval theorem. The same conclusion holds for four crossings when just one of the two later jumps uses $b$. Together with the previous results for three, six and at least seven crossings, a live one-site counterexample must have **exactly four crossings, with both later jumps using $b$**. Each jump that is described as later starts at $i>t$ when read backwards. All claims concern the chosen parents.

Section 5 further forces the sole hole to be $2P$ immediately after $P+u$, with $P>3u$. Both later jumps must use $P+u$. Replacing both uses by $P$ must lower the endpoint binade. The example ending at 131285 exhibits that loss.

## 1. The two jumps out of the missing predecessor site

Use the integer sites of time. A jump is the interval $I=(j,i]$, and its integer weight $w_I$ is the number of chronological doublings in it. Write $d$ for the total number of such doublings, $f=L-d$, and $B=n/2^d$. For a set of intervals $G$, let $P(G)$ sum $2^{-w(S)}$ over pairwise-disjoint subfamilies, including the empty one. Write $\lambda(x)=\lfloor\log_2 x\rfloor$ for any positive dyadic number. Its terminating binary population is invariant under a power-of-two shift.

Let $X$ be the five crossing intervals and $H$ all the others. Set $h=|H|=f-4$, $A=P(H)$, $g=\lambda(A)$, $K=2^g$, and $U=2^{h-g}$. Each backward path selects exactly one crossing interval. If $H_I$ consists of the intervals of $H$ disjoint from $I$, its contribution to $B$ is $Y_I=2^{-w_I}P(H_I)$. Thus $B=\sum_{I\in X}Y_I$. Each term is at most $A<2K$. Each term has population at most $U$ by the interval theorem: deleting $c$ vertices reduces mass by a factor of at most $2^c$, so $\lambda(P(H_I))\ge g-c$. If $Y_I>K$, its weight is zero. If also $H_I\ne H$, its population is at most $U/2$, since its graph has at most $h-1$ vertices and its binade is at least $g$.

Let $p$ be the index of the larger parent of $a_t$, and $m=t-1-p\ge1$. The two jumps from $t$ have combined mass

$$
M=A\,a_t/b,\qquad \nu(M)\le 2^{h+1-m-\lambda(M)}.
$$

For completeness, the intervals of $H$ split at $t$ into a left prefix ending at $b$ and a right factor. Both jumps from $t$ leave exactly the same right factor. Holding it fixed replaces the prefix value $b$ by $a_t$, giving the displayed identity. Every one of the $m$ steps after $a_p$ and through $b$ is a nondoubling since its value is strictly less than $a_t\le2a_p$. Delete those steps in this pair of branches and append $a_t$ to $a_p$. If that new step is a nondoubling, the model for $M$ has $h-m+1$ interval vertices. If it is a doubling, the model has $h-m$ interval vertices and mass $M/2$. Both give the displayed bound. In particular $A<M<2A$ and $\nu(M)\le U$.

When $\lambda(B)\le g+2$, the bound for $M$ and those for the three later jumps total at most $4U$, within $2^{f-\lambda(B)}$. Otherwise $8K\le B<10K$, the allowed population is $2U$, and $M>2K$ since each of the three later terms is strictly below $2K$. Hence $\nu(M)\le U/2$. At most one of the five individual terms can be at most $K$, since $2K+3(2K)=8K$ is a strict upper bound on the sum if two terms are at most $K$.

## 2. A crossing can supply the empty choice

If a crossing $E$ has weight zero and is disjoint from all of $H$, delete it and drop the requirement to cover $t$. In the remaining interval graph, a disjoint family selecting a crossing already represents an allowed choice. One selecting none extends uniquely by $E$, with unchanged weight. Thus $B=P(H\cup(X\setminus\{E\}))$ on exactly $h+4=f$ vertices. The interval theorem gives the result directly. In the rest of the proof every crossing with $Y_I>K$ therefore has a proper link $H_I\subsetneq H$.

## 3. When two later jumps are nested

Let $I\subset J$ be two of the three later crossing intervals. Physical weights count marks, so $w_I\le w_J$. Also $H_J\subseteq H_I$ and $Y_J\le Y_I$. In the outstanding binade at most one term is at most $K$. It follows that $Y_I>K$, $w_I=0$, and $H_I$ is proper. Adjoin $J$ to $H_I$. Its link there is exactly $H_J$, so

$$
Y_I+Y_J=P(H_I\cup\{J\}).
$$

This graph has at most $h$ vertices. If $Y_J>K$, the pair exceeds $2K$, so its population is at most $U/2$. The third later term costs at most $U$, and $M$ at most $U/2$. If $Y_J\le K$, the pair still exceeds $K$, so it costs at most $U$. The third later term exceeds $K$, has a proper link, and costs at most $U/2$. In either case the total is at most $2U$. This uses an exact representation of the sum before bounding its population.

## 4. Moving the last bypassed addition to its only use

Suppose $b$ is used only once after $t$, at $a_r=S+b$, with $S=a_{r-1}$. Write $b=P+u$, where $P=a_{t-2}$. This is a nondoubling star step. In fact $u<a_p$, since $a_p\le P$ and $P+u=b<a_t\le2a_p$. Neither parent of $a_t$ uses $b$. Delete $b$, keep the rest of the prefix, and replace $S+b$ by

$$
S+P,\qquad (S+P)+u.
$$

Both operands are available, and the new intermediate lies strictly between $S$ and $S+b$. Later entries keep all their parents. The endpoint and length are exactly the same, and all vertices of the replacement remain live. If $p=t-2$, the new chain is star. Otherwise $t$ is still its sole missing-predecessor step. Its two parents are unchanged and the old later jump to $b$ is replaced by two jumps to $P,u$, both crossing that site. All other crossing occurrences persist. The crossing count increases by exactly one. Unlike moving the entire bypassed block, this operation permits arbitrary later uses of the other entries in that block.

For five crossings, order the three later jumps by increasing source indices. If none is contained in another, their lower endpoints are strictly increasing. Liveness requires some later jump to land on $b$, the largest possible lower endpoint. It therefore lands there only once. The exchange just proved gives a star chain or a six-crossing chain of the same length. The [six-crossing theorem](six-crossings.md) proves the bound in the latter case. This finishes the proof for five. For four crossings with one later use of $b$, apply the same exchange: it gives a star or a five-crossing chain. Liveness guarantees at least one later use of $b$. There is no circular dependence: the earlier six-crossing theorem does not use this result.

## 5. What remains with four crossings

Suppose both later jumps land on $b$. Their intervals $I_1\subset I_2$ are nested. Now $h=f-3$. In the remaining binade $4K\le B<8K$ the budget is $2U$. Write $Y=Y_1+Y_2$, $w=w_1$, and $c=h-|H_{I_1}|$. Adjoining $I_2$ with weight $w_2-w$ to $H_{I_1}$ represents $2^wY$ on $h-c+1$ vertices. If its population bound exceeds $U$, then $Y/K<2^{1-c-w}$. The case $c=w=0$ was already settled by the empty-choice argument. Otherwise $Y<K$, giving $M>3K$ and $A>3K/2$. Now $M$ costs at most $U/2$. Unless **both** individual later links cost the full $U$, their bounds total at most $3U/2$, which closes the case. These are necessary conditions for this proof to fail, and do not assert a violation.

**Only one bypassed vertex can remain.** In the outstanding case $M>3K$. Let $G$ consist of the left prefix through $a_p$ and the entire right graph. Since the bypass from $a_p$ to $b$ has no doublings, this deletes exactly $m$ interval vertices from $H$ and

$$
P(G)=A\,a_p/b\ \ge M/2>3K/2,\qquad P(G)\le A<2K.
$$

Thus $G$ has binade $g$ on $h-m$ vertices. The interval bound on **any induced subgraph** of $G$ is at most $U/2^m$, by the deletion estimate in section 1. Write the bypass as $b=a_p+u_1+\cdots+u_m$. Each $u_j$ is a value in the prefix through $p$: in its star step the other parent is at least $a_p$ and the result is below $2a_p$.

Each later crossing lands on $b$. Its mass is therefore the full left prefix mass $b/2^{d_b}$ times its right link mass and its jump weight factor, where $d_b$ counts marks through $b$. Expand $b$ into the $m+1$ summands just given. For a summand $a_e$ with $e\le p$, its contribution, up to a power-of-two shift, is the interval polynomial of the prefix through $e$ times that same right link. This disjoint union is an induced subgraph of $G$. Consequently each later crossing costs at most $(m+1)U/2^m$. Since $M>3K$, the paired initial bound of section 1 costs at most $U/2^m$. The total cost is at most

$$
\frac{2m+3}{2^m}\,U\le 2U\qquad(m\ge2).
$$

At $m=2$ the coefficient is $7/4$ and it decreases thereafter. Accordingly the remaining local prefix has the precise form $P,\ b=P+u,\ a_t=P+v$, with $u<v\le P$. There are precisely two later jumps across $t$, and both land on $b$. This is a necessary form, and the chain outside those steps may be arbitrarily long.

**The mandatory operation in the residual case is an actual doubling of the older value.** Write $P=a_p$, and let $C=P(H_R)/2^{d_b}$. Here $C$ denotes a common scalar factor, distinct from the function $P(G)$ on graphs. Then $A=C(P+u)$, $M=C(P+v)$, and $3K/2<CP<2K$. In particular $Cu<K/2$ and $P>3u$. Also $Cv=M-CP>K$, so $v>P/2$.

The graph for the prefix through $P$ times $H_R$ has bound $U/2$ and binade $g$. Its induced subgraph for the prefix through $u$ times $H_R$ has bound at most $U/2$. If the latter bound is at most $U/4$, use the expansion $b=P+u$ at each of the two later jumps. Their two $P$ terms cost at most $U/2$ each and their two $u$ terms at most $U/4$ each. Together with $M$ this is at most $2U$, as required.

If the induced bound stays $U/2$, let $c'$ be the number of deleted interval vertices. The new binade is exactly $g-c'$. The mass ratio (before to after) is therefore strictly greater than $(3/4)2^{c'}$, since the mass before is $CP>3K/2$. This is impossible if one deleted vertex has positive weight or two deleted vertices conflict: even without conflicts with retained vertices, their possible extensions then have total weight at most $(3/4)2^{c'}$. Thus all deleted prefix jumps have zero weight and are pairwise disjoint. After $u$, a nondoubling other than the immediately following operation cannot occur before reaching $P$. If its predecessor is a doubling, its jump has positive weight. If its predecessor is a nondoubling, the two deleted jumps both contain the predecessor site. The segment from $u$ to $P$ is therefore a string of doublings, possibly preceded by a single star addition at the first step. Because $P>3u$, the segment ends in a doubling, and every earlier value is at most $P/2$. Since $v>P/2$, necessarily $v=P$. The remaining chronological pattern is therefore

$$
P,\qquad b=P+u,\qquad 2P,\qquad \ldots ,
$$

with two later references to $b$. The prefix up to $u$ may be any star chain.

In this pattern there is a useful test on the entire right suffix. In both later uses replace $b=P+u$ by $P$, keep the indicated parents elsewhere, and remove the now-unused step producing $b$. The result is a star chain of length $L-1$: the step producing $2P$ is now a chronological doubling. Every later step still adds a positive value to its predecessor. By linearity the new endpoint $n_P$ is precisely the contribution of the mandatory pair plus the $P$ parts of the two later crossings. If $\lambda(n_P)=\lambda(n)$, the construction bound for this star chain costs at most half the original budget, namely $U$ in the outstanding binade. Each of the two omitted $u$ contributions costs at most $U/2$ by the induced-prefix estimate above. Thus a remaining counterexample **must drop a binade when the $u$ portions of the two later uses are removed**.

Even when the binade drops, put $z=n-n_P$. We have $n_P>n/2$, since $P>b/2$ and the mandatory pair is unchanged. Thus $\lambda(n_P)=\lambda(n)-1$, and the star bound on $n_P$ alone is the full original budget. The two omitted contributions have population at most $U$ altogether. The carry out of the top of $n_P$ must propagate from at or below $\lambda(z)$, giving at least $\lambda(n_P)-\lambda(z)+1$ carries. Closure therefore still follows whenever $\nu(z)$ is at most this distance; $U$ at most this distance also suffices without evaluating $\nu(z)$.

For an example of failure of the first estimates, take

    1 2 3 4 7 14 15 28 56 71 142 284 568 1136 1151

Use $4=3+1$, $28=14+14$, $71=56+15$, and $1151=1136+15$. There is a sole hole at 28 and both later jumps land on 15. Here $A=15/4$, $K=2$, $U=8$, $M/K=7/2$, and $Y/K=255/256$. The initial pair and the two individual later bounds total $4+8+8=20$, over the allowed 16. The nested-pair bound for the two later terms is also 16. The endpoint itself has eight ones. This shows where these estimates lose information and makes no optimality claim.

The refined prefix estimate can settle this $1151$ example. There are also **equality cases** in the remaining structural pattern. Let $m=2^j\ge4$, $u=2^m-1$ and $P=2^m u$. Build $u$ in $m-1+j$ star additions by iterating $R_{2k}=2^k R_k+R_k$ from $R_1=1$. Double $m$ times to $P$, and then form $b=P+u$, $2P$, $4P$, and $T=4P+b$. Double $T$ another $D\ge2m$ times and add $b$ a second time. This gives $n=2^D T+b$. The counts are

$$
b=2^{2m}-1,\qquad T=2^{2m+2}+(2^{2m}-1)-2^{m+2}.
$$

The low block of $T$ has just one of its $2m$ ones removed, so $\nu(T)=2m$. The shifted $T$ and $b$ are disjoint. Hence $\nu(n)=4m$, $\lambda(n)=D+2m+2$, and $L=D+2m+j+4$. In particular $\nu(n)=2^{L-\lambda(n)}$ at arbitrarily large construction budgets and lengths. For $m=4,D=9$, $u=15$, $P=240$, $b=255$, and $n=622335$: sixteen ones, with budget sixteen. This equality concerns the stated chain length. It makes no assumption of optimality.

There is also a general certificate for some members of the remaining pattern. Suppose the prefix ends at $u$ after $L_0$ steps, $P=2^e u$, and the tail consists exactly of $b=P+u$, $2P$, $a$ doublings, adding $b$, $D$ doublings, and adding $b$. For $a,D,e\ge1$ put $q=a+1$, $V=2^{L_0-\lambda(u)}$. Then

$$
n=2^{D+e}(2^q+1)u+2^D u+2^e u+u.
$$

If $\lambda((2^q+1)u)=\lambda(u)+q+1$, the star prefix for $u$ followed by $q$ doublings and one addition of $u$ proves $\nu((2^q+1)u)\le V$. Thus $\nu(n)\le4V$. This fits the original budget: the quotient $n/u=2^{D+e+q}+(2^D+1)(2^e+1)$ is below $2^{D+e+q+1}$, and $L=L_0+D+e+q+3$, hence $L-\lambda(n)\ge L_0-\lambda(u)+2$. The equality family above meets the multiplier test with $q=2$. It illustrates how keeping the shared prefix in a population bound gives a sharper conclusion than charging each occurrence of $u$ separately.

The projected-star test can genuinely lose a binade even for this simple tail. Take $u=385$, $e=2$, $a=1$, $D=4$ after an ordinary binary star prefix for $u$. Then $P=1540$, $b=1925$, and the two uses of $b$ give $8085$ and $131285$. In the projected chain these give $7700$ and $124740$. The latter is below $2^{17}$, while $131285$ is above it. Also $(2^{a+1}+1)u=1925$ does not enter the extra binade needed by the multiplier test. This example shows why agreement of the two binades cannot be assumed.

**A separate carry bound on that same simple tail.** The expression for $n/u$ is symmetric in $e,D$, and the two constructions have the same length. Choose the order with $D\ge e$. Write $b=(2^e+1)u$, $T=2^{e+a+1}u+b$, so $n=2^D T+b$. Put $k=\lambda(u)$. If $\lambda(n)\le k+D+e+a+1$, its budget is at least $8V$, and five shifted copies of $u$ cost at most $5V$. In the only other binade the budget is $4V$. If $\lambda(b)=k+e+1$, the star construction for $b$ costs at most $V$, giving $\nu(n)\le3V$. If $\lambda(T)=k+e+a+2$, form $T$ by the star prefix through $u$, the doublings to $P$, another $a+1$ doublings, and two successive additions of $P,u$. This charges at most $2V$ for $T$ and $2V$ for $b$, as required.

Otherwise $\lambda(b)=k+e$ and $\lambda(T)=k+e+a+1$. The final addition crosses the binade of $2^D T$. Its carry must pass through every column from $\lambda(b)$ through $\lambda(2^D T)$ inclusive, since $b$ has no bits above its leading one. Each carry reduces the sum of binary populations by one. Hence

$$
\nu(n)\le 5V-(D+a+2).
$$

In particular **$\max(e,D)+a+2\ge V$ suffices** throughout this simple-tail class. The example $131285$ passes this stronger test: its binary star prefix for $385$ has $V=4$. The label in the exact checker refers specifically to the general four-crossing estimates through the projected-star test.

## Checks and provenance

The [exact checker](check_five.py) reconstructs the interval sums, checks the budgets in the relevant binade, and rebuilds the exchanged chains with labelled parents. Run `python check_five.py --depth 9` next to the existing `check_spines.py`. At lengths 8 and 9 the existing live, parent-labelled generator gives 6,275 and 83,443 five-crossing graphs respectively. Of these, 8 and 48 reach the hard binade, all handled by the empty-choice case. The checker therefore also supplies longer, explicit hard-binade controls: 257 rewrites to star, 1127 rewrites to six crossings, and 1128 and 1048 exercise the two different nested-pair estimates. These checks validate implementations and examples; the all-length result follows from the argument above and its stated input theorem.

At length 9, 79,221 live four-crossing graphs were checked. Moving a singly used top gave a star chain in 60,676 cases and a five-crossing chain in 10,132. The other 8,413 had repeated top use. This last count precedes the binade and bypass-length estimates of section 5. Statements about the benchmark are counts of parent-labelled graphs; distinct graphs can have the same endpoint.

The [four-crossing checks](check_four_bounds.py) also distinguish the projected-star case from the $131285$ boundary example and verify the equality-family arithmetic.

For related work on nonstar steps and Scholz's conjecture, see [Bahig and Nakamula (2002)](https://doi.org/10.1006/jagm.2002.1212). The mathematical dependencies here are the path identity, the weighted interval theorem and the earlier six-crossing deduction linked above.
