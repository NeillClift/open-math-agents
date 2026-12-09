# The pure four-crossing tail for arbitrary spacings

Conditional on the computer-assisted weighted interval argument of 8 December 2026, the construction below satisfies the Knuth–Stolarsky population bound for every positive tail spacing and every star prefix. The proof uses the existing numerical certificate at its published cutoffs. The special role of the number three in its last stage is checked by [a short supplementary program](check_four_prerequisite.py).

## The construction

Let a star prefix end at $u$ after $L_0$ steps. Form $P=2^e u$ by doubling, followed by $b=P+u$, $2P$, another $q-1$ doublings to $2^qP$, addition of $b$, another $D$ doublings, and addition of $b$ again. Here $e,q\ge1$ and $D\ge0$. Then

$$
 n=u[2^{D+e+q}+(2^D+1)(2^e+1)],\qquad L=L_0+D+e+q+3.
$$

We prove $\nu(n)\le2^{L-\lfloor\log_2 n\rfloor}$. This is a construction bound. Its exponent agrees with the optimal small-step count when the construction is shortest. A star continuation based only on this endpoint also satisfies the bound: normalize its entries by the endpoint and let its last value be $m$. Execute that normalized star sequence on $u$ first, ending at $mu$, and then perform the displayed construction. Both the final integer and the total length agree.

Write $u=2^{d_0}A$ with $A=P(I)$ the weighted independence sum of its star interval graph, $h=|I|=L_0-d_0$. Put $c=2^{-q}, x=2^{-e}, y=2^{-D}$. It suffices to prove

$$
   F=A[1+c(1+x)(1+y)],\qquad \nu(F)\le2^{h+3-\lambda(F)}.
$$

Indeed $n=2^{d_0+D+e+q}F$. The graph arguments allow any finite interval graph $I$ with arbitrary nonnegative integer weights.

## Spacings already covered

If $D=0$, use a direct star rewrite. Starting at $P$, double $q$ times to $Z=2^qP$, then add $2P,u,u$. This gives $Z+2b$ in the original $q+3$ steps after $P$. If $q=1$, append to $I$ the interval graph on four vertices having two adjacent universal weight-zero vertices and two nonadjacent vertices of weights $e,D$. The latter can be represented at two distinct sites, with each universal interval covering both sites. Its independence sum is $2+(1+x)(1+y)$: either select one of the two universal vertices, or select from the other two. Thus the new mass is $2F$, with $h+4$ vertices. Its bound is exactly the required $2^{h+3-\lambda(F)}$.

The [wheel transfer](four-wheel-transfer.md) proves the statement for $q=2$. If $e=q$ or $D=q$, the multiplier is a three-vertex path independence polynomial. For example with $e=q$ its four nonconstant exponents are $q,2q,q+D,2q+D$. Give the leaves weights $q,q+D$ and the middle weight $2q$. Append the path disjointly to $I$. The weighted interval theorem gives exactly the required three-vertex budget.

Suppose next that $e<q$ (the expression is symmetric in $e,D$). Write $k=\lambda(A)$ and $V=2^{h-k}$. Since $c\le1/4$ and $x,y\le1/2$, $1+c(1+x)(1+y)<2$. If $\lambda(F)=k$, the budget is $8V$ and the five shifted copies of $A$ cost at most $5V$. Otherwise $\lambda(F)=k+1$, with budget $4V$. As $x\ge2c$,
$$
  (1+x)(1+y)-1=x+y+xy\;\ge x(1+y)>c(1+x)(1+y).
$$
Therefore $A(1+x)(1+y)\ge F\ge2^{k+1}$. Its two isolated positive vertices appended to $I$ give population at most $2V$. The remaining copy of $A$ contributes at most $V$. This proves the stated bound. It remains to treat $q\ge3$, $e,D>q$.

## Three choices with a prerequisite

Use three new positive symbols $r,i,j$ of weights $q,e,D$. A subset is allowed if selecting either $i$ or $j$ requires selecting $r$. The five possibilities give $1+c(1+x)(1+y)$. They are independent of the prefix graph and touch none of its zeros. A **prefix of symbols** below always means the set of positions already available in the relevant ordering. It is closed under prerequisites when it contains $r$ whenever it contains a child. Intersecting an allowed choice with such a prefix gives an allowed choice on that prefix.

We verify the hypotheses and order of application in the [star proof](../star/proof.md) and [its finite checker](../star/check_interval.py). This is an application of the proof behind the weighted interval theorem. The three-symbol choice rule need not itself be the independent sets of a graph.

**Essentiality (source lines 21–25).** Fix $q,e,D$ as above. If a counterexample exists, minimize the order of $I$ over all weighted interval graphs, including the empty one. Put $C_0=\lambda(F)$. For a vertex of $I$, the unchanged three-symbol multiplier factors through deletion and link. The link in $I$ loses at most a factor two per deleted neighbor relative to deletion, since every activity is at most one. If deletion retained binade $C_0$, minimality would bound the populations of the two summands by $2^{h+2-C_0}$ each. Thus removing any prefix graph vertex lowers the binade.

For the special symbols, forbid one child, say $i$. The restricted mass $B=A[1+c(1+y)]$ is represented by a two-vertex clique of weights $q,q+D$ appended to $I$. The omitted mass is $cxA(1+y)$, a shift of $J=A(1+y)$ represented with one extra vertex. Since $B/J=1/(1+y)+c\le2$, if $B$ retained the binade $C_0$ then $\lambda(J)\ge C_0-1$. The weighted interval theorem would bound both populations by $2^{h+2-C_0}$. This rules out that case. The other child works identically. Forbidding the root forbids both children, giving a subfamily of either deletion. Thus every proper restriction of the available graph vertices and symbols has mass below $2^{C_0}$. This proof also handles an empty prefix graph.

**Zeros and grades (lines 25–65).** A simplicial zero in $I$ can be removed with the usual increment to its neighbors' weights, halving $F$ at the cost of one vertex. Minimality excludes one. There are always three true positives. Apply the zero decomposition $S,Z,R$ to $I$ alone. In the conditional expansion add the three symbols to the potential positive set; use only their five allowed choices. They have untouched-anchor count zero and grades equal to their weights. For each allowed assignment the incidence inequality for grades holds on $I$ and adds zero for the new symbols. In (2) the all-subsets product upper bound thus still holds. In (3) fixing the outside assignment can forbid some inside assignments. Every remaining inside term obeys the same denominator and residual multiplicity bound, and there are at most the original number of assignments. The same argument gives (6), its rank consequence (7), and the tail bounds. These estimates apply even when an arbitrary light subset fails to contain a prerequisite because they only bound individual conditional sums from above.

**Normalized prefix and propagation (lines 67–109).** Absorb the contained ordinary anchors in $I$ alone. The new symbols have positive raw weights and no ordinary anchors or residual neighbors. Proper positive prefix masses still lie below their threshold, since absorption preserved each conditional contribution. For the suffix product (5), use a prefix closed under prerequisites. Projecting every full allowed choice onto it preserves admissibility. Dropping restrictions on the suffix then gives the same product upper bound, including the factors for newly touched anchors. This works at all intermediate prefixes of the ordering used below. In the special estimate for the final two positions one can still keep their common ordinary-anchor exclusions and discard their other restrictions, giving the same upper bound.

The checker uses its propagation seed only for an initial segment of the positives ordered by nondecreasing **raw** weight, with arbitrary order among ties. Such a segment is closed under prerequisites because $q<e,D$. For extending a seed the proof orders the remaining suffix by raw weight, then possibly exchanges the last two positions according to raw weight plus their private untouched-anchor counts. The exchange cannot put a child before its root. If the exchanged pair is root and child, both private counts vanish, and their strict raw order is preserved. If at most one is in the exchanged pair their mutual order is unchanged. Consecutive prefixes in that propagation therefore stay closed under prerequisites. Propagation's bounds concerning sums of the smallest *numerical shifts* do not reorder or project the family a second time. In the terminal argument, deleting the final positive from any choice containing it gives an allowed choice on the preceding prefix, since the final positive cannot be a prerequisite for an earlier child. The required link multiplicity is therefore bounded by the prefix multiplicity, after removing free ordinary anchors exactly as in the source. This verifies (4) in every use made below. In particular there is no need to apply it to a seed containing a child without its root.

**The scalar and exact stages (lines 111–143).** The scalar recursion uses sorted raw-weight initial segments. Its conditional numerator bounds, clipping of proper prefixes, product bound for the suffix, final excess estimate and seed tests are consequently valid. The numerical inputs to the original scalar recursion have not changed. Its 64 candidate rows and 392,984 light spectra give the same 27 surviving pairs of sorted light weights and successive new-anchor counts. Over **all entries of all 27 light-weight lists**, the largest weight is 3. The supplementary checker asserts this directly by calling the original scalar recursion.

Each child has weight greater than 3. Neither can occur on any exact-stage light list that survives the scalar tests. The root, if present in such a list, is a freely selectable isolated positive. Thus every actual light prefix on these traces is an ordinary allowed graph layout of the original exact checker. Each prefix reaching the threshold must be full by essentiality; for a lower prefix, the mass bound for the rest and every seed call are valid by the preceding paragraph. The heavy children can remain in the suffix and its upper bound allows all subsets. If a child has weight from 4 through 7, it belongs to the full light list and that list is already excluded by the scalar stage. The original exact test finds no surviving endpoint or suffix. This contradiction finishes the proof for $q\ge3$ and $e,D>q$, completing the pure-tail class.

## An example beyond both binade projections

Take $u=(2+1)(2^2+1)(2^9+1)(2^{13}+1)=63045135$, constructed by successively multiplying by these four factors with star steps. Set $q=4,e=5,D=10$. The endpoint is $35186309430255$, in binade 45 with 24 ones. The prefix budget is $V=16$. The earlier spacing estimate gives $D+q+1=15<V$. Deleting the second use of $b$ leaves $35184228940800$, in binade 44. Its omitted summand $2080489455$ has 20 ones against 15 guaranteed carries. Replacing both uses of $b$ by $P$ also drops to binade 44, with 20 omitted ones against ten guaranteed carries. The construction is covered by the prerequisite proof.

## Reproducing the finite step

Run the [supplementary checker](check_four_prerequisite.py) with Python 3.10 or later and assertions enabled. It calls the original exact and scalar routines, checks the maximum surviving light weight, and checks the core identities and ordering assertions on explicit short inputs. Its mathematical dependency is the same star proof package used for the wheel transfer. A suffix that uses both the second sum and an earlier value, a general construction of $P$ from $u$, or an earlier nonstar prefix lies outside this transfer.
