# How far apart must the two references to the bypassed value be?

8 December 2026. These are new deductions from section 5 of [the five-crossing note](five-crossings.md), with the same dependence on the draft weighted interval theorem. All lengths below are lengths of the specified constructions. Optimality of the displayed examples is unnecessary.

## Two references, two measurable quantities

Fix a live, parent-labelled chain of length $L$ with one missing predecessor, at site $t$, and exactly four jumping parent occurrences crossing that site. The earlier proof settles all but the following possibility. Three consecutive entries are $P,\ b=P+u,\ 2P$, where $P>3u>0$. The two later crossing occurrences, at steps $r<s$, both add $b$ to the preceding entry.

Let $S_1,S_2$ be the numbers of backward paths from the endpoint to the gates $r,s$, respectively. Two identical parent occurrences count separately. Each use of $b$ contributes $bS_i$ to the endpoint. Thus $S_i$ is also the coefficient of a unit injected at that use. Put $x=u/P$.

Use the notation of the earlier proof: $H$ is the ordinary interval graph after deleting the four crossings, $A=P(H)$ is its independent-set mass, $h=|H|$, $K=2^{\lfloor\log_2 A\rfloor}$, and $U=2^{h-\lfloor\log_2 A\rfloor}$. The normalized endpoint $B=n/2^{d_0}$, where $d_0$ is the total number of chronological doublings, has the form $M+Y_1+Y_2$. The two jumps at $t$ contribute $M=2A/(1+x)$. The two later jumps contribute $Y_i=bS_i/2^{d_0}$. In the outstanding binade $B\ge4K$ and the allowed population is $2U$.

For the first later interval $I_1=(t-1,r]$, let $c$ be the number of vertices in $H$ intersecting $I_1$, and $w$ its weight (the number of chronological doubling marks it crosses). Put $j=c+w$.

**Separation theorem.** If the preceding four-crossing tests have all failed, then $j\ge1$ and

$$
  (1+u/P)(1+S_2/S_1)<\frac{2^{j+1}}{2^{j+1}-1}.
$$

In particular $S_1>3S_2$. The factors quantify two different obstructions: closeness of $b$ to $P$ and the fraction of the endpoint coming through the second reference. The strict inequality matters at equality.

**Proof.** The $j=0$ case gives the empty-choice representation of the previous note. Otherwise the nested-pair interval graph on $h-c+1$ vertices represents $2^wY$, $Y=Y_1+Y_2$. If this graph costs at most $U$, the earlier bound on $M$ settles the case. Failure therefore implies
$$
Y<2^{1-j}K.
$$
Deleting the $c$ neighbors from $H$ can reduce its mass by at most $2^c$: erase those vertices in a chosen independent set and count at most $2^c$ extensions, each of weight factor at most one. Consequently $Y_1\ge2^{-j}A$. It follows that $A(1+S_2/S_1)<2K$. On the other hand $M=B-Y>(4-2^{1-j})K$, so $A>(1+x)(1-2^{-j-1})\,2K$. Combining the two strict bounds gives the result. Since $x>0$ and $j\ge1$, $1+S_2/S_1<4/3$.

## Actual doublings between the two references

Let $D$ be the number of chronological doublings strictly between $r$ and $s$. In any outstanding case
$$
             2^D\ \le\ S_1/S_2\ \le\ 2^{D+1}.
$$
If no later addition refers back to an index strictly before $s$, the ratio is exactly $2^D$. Therefore **at least $j$ actual doublings must intervene**, or at least $j+1$ if there is no such later reference. In particular every case with zero intervening doublings is settled, for arbitrary left prefixes and right continuations.

Here are the structural details behind the upper bound. The link of the second later interval must have the full individual bound $U$. If it deletes $c_2$ vertices of $H$, its mass has binade $\log_2 K-c_2$. Since $A>3K/2$, the ratio of the old mass to the link mass exceeds $(3/4)2^{c_2}$. A positive weight among the deleted vertices, or a conflicting pair among them, would limit the extension factor to at most $(3/4)2^{c_2}$. Hence these vertices have weight zero and are pairwise disjoint. In particular this holds for all ordinary right jumps whose lower endpoint is less than $s$.

There can be no ordinary nondoubling between $t$ and $r$: the first such jump would have to cross a chronological doubling, or reach left of $t$, introducing another crossing. Between $r$ and $s$ there can be only one ordinary nondoubling, immediately after $r$. If its predecessor were a doubling its jump would have positive weight; if its predecessor were an ordinary nondoubling the two jumps would meet at the predecessor site. Any jump at $r+1$ uses a minor parent of index at most $r-1$, so it introduces no second copy of a unit injected at $r$.

After $s$, a reference before $s$ can occur only at $s+1$. If $s+1$ doubles, any later such return crosses that mark. If $s+1$ does not double, its jump already contains site $s$ and any subsequent return would meet it there. Thus at $s$ the two injected coefficients are $(2^D,1)$. A return at $s+1$ adds at most $(2^D,0)$, since every earlier value has first coefficient at most $2^D$. Every subsequent operation adds pairs whose ratios lie between the displayed endpoints. If $s$ is the endpoint, the pair there already gives equality on the left. This proves the claimed bounds. Finally the separation theorem gives $S_1/S_2>2^{j+1}-1$. Comparison with the two power-of-two bounds proves the statements about $D$.

## Delete the second use alone

Put $n_-=n-bS_2$. There is a star chain for $n_-$ of length at most $L-1$. Delete the vertex forming $b$, so the next step is now a chronological doubling to $2P$. At the first later use replace adding $b$ by adding $P$ and then $u$. At the second later use skip that addition, redirecting its output to its predecessor. Each surviving step still adds a positive available value to its predecessor. The net cost is $-1+1-1=-1$. The linear expression for the endpoint proves the formula, including when the deleted output had several later uses.

In the outstanding binade the contribution $bS_2$ has population at most $U$ by its individual link. Thus if $n_-\ge2^{\lambda(n)}$, the shorter star chain gives $\nu(n_-)\le U$ and subadditivity proves $\nu(n)\le2U$. When this deletion drops a binade it can also be tested by the existing carry-distance argument, using $bS_2$ as the omitted amount. Indeed $n_->n/2$ since $M>0$ and $Y_1\ge Y_2$. This is an additional projection of the graph, valid whether or not the earlier projection succeeds.

For example, take

    1 2 3 6 12 24 25 50 51 102 204 408 816 918 1632 2550 4182
    8364 16728 33456 66912 133824 267648 535296 536214

The prefix uses $25=24+1,\ 51=50+1$; $918=816+102,\ 1632=2\cdot816,\ 2550=1632+918,\ 4182=2550+1632$. The next seven steps double and the final addition uses 918 again. Here $S_1=128,S_2=1$. The earlier projection gives 523056, below $2^{19}=524288$, and its omitted part 13158 has eight ones against a guaranteed six carries. The new deletion gives 535296, above the threshold. Its star construction replaces $2550=1632+918$ by $2448=1632+816,\ 2550=2448+102$. The old test fails and the new theorem certifies this labelled example.

## Arbitrarily spaced pure-doubling segments

There is a further all-prefix result for a simpler shape. Construct $u$ by any star prefix of length $L_0$, double $e$ times to $P=2^eu$, form $b=P+u$, then $2P$, continue to $2^q P$, add $b$, double $D$ times, and add $b$ again. Assume $q\ge2$ and $e,D\ge1$. Set $V=2^{L_0-\lambda(u)}$. The endpoint and length are
$$
n=u[2^{q+e+D}+(2^e+1)(2^D+1)],\qquad L=L_0+q+e+D+3.
$$

**The construction bound holds whenever $\min(e,D)\le q$ or $|e-D|\le q$.** This covers unbounded lengths and arbitrary star prefixes. It extends to a later star suffix based only on this endpoint: if that suffix multiplies by an integer $m$, perform its normalized star chain on $u$ first and use $mu$ as the new prefix value, at exactly the same total length.

To prove it, interchange $e,D$ if necessary so $e\le D$. Write $k=\lambda(u)$ and $E=2^{-q}(1+2^{-e})(1+2^{-D})<1$. If $\lambda(n)=k+q+e+D$, five copies of $u$ cost at most $5V$, within the budget $8V$. In the other binade we have $u(1+E)\ge2^{k+1}$ and a budget of $4V$. If $e=D$, two equal summands combine identically, leaving four copies.

* If $0<D-e<q$, group $u(2^D+2^e+1)$. Its value divided by $2^D$ is $u[1+2^{-(D-e)}(1+2^{-e})]>u(1+E)$. The group's star construction from $u$ costs $D+2$ steps, and its population is at most $2V$. Two other copies of $u$ finish the bound.
* If $e<q$ and $e<D$, group $u(2^{e+D}+2^D+2^e)$. Its relative excess over $2^{e+D}u$ is $2^{-e}+2^{-D}>E$, since $2^{-e}\ge2\cdot2^{-q}$ and $(1+2^{-e})(1+2^{-D})\le15/8$. The binary star construction of the group costs $e+D+2$ or fewer steps and once again its population costs at most $2V$.
* On either boundary $e=q$ or $D-e=q$, the normalized factor $1+E$ itself is an interval polynomial on three vertices. Its four nonconstant terms have exponents $q,q+e,q+D,q+e+D$ (negative powers of two). If $e=q$, the first and third sum to the fourth. If $D-e=q$, the first and second sum to the third. Use those two addends as the weights of the two leaves of a three-vertex path and use the fourth, as-yet-unassigned term as the middle vertex weight. The only independent pair is the pair of leaves. Adjoin this path disjointly to the interval graph of the prefix through $u$. If the prefix has $d_u$ chronological doublings its graph has $L_0-d_u$ vertices and mass $u/2^{d_u}$. The enlarged graph has three further vertices and mass $n/2^{d_u+q+e+D}$. Its interval bound is exactly $2^{L-\lambda(n)}$.

Example exercising the group-of-three argument: $u=99(2^{60}+1)$ has a star prefix built by successively multiplying by $3,33,2^{60}+1$. Take $q=2,e=3,D=4$. Then $V=8$, $n=665u=75902587255791770730795$, and the budget is 32. The earlier projected-binade and final carry-distance tests both miss, and the previous spacing estimate gives only $4+2+1=7<V$. Here $D-e=1<q$; the group is $25u$, and the argument applies without examining the digits of $u$.

## Scope and checks

The ratio theorem is a necessary condition for a case to remain open under the stated estimates. It is not a general assertion that the two references in every chain of this shape have unequal multiplicity. For example, if $s=r+1$ is the endpoint, the two multiplicities are equal; the earlier tests or the preceding argument suffice. See [the exact checks](check_four_separation.py) and [the right-side constructions](four-right-normal.md). The subsequent [one-nonstar-step proof](one-nonstar-step.md) uses this reduction and a further weighted-sum argument to cover the remaining case. The underlying interval theorem is a computer-assisted research result awaiting independent review.
