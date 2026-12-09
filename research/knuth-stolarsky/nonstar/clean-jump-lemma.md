# Which jumps must lower the binade in a least Knuth–Stolarsky counterexample?

New deduction, 8 December 2026. Let $n$ be the least positive integer violating the ordinary conjecture $\nu(n)\le 2^{\ell(n)-\lambda(n)}$, if it exists. Fix **any shortest chain** for $n$, including a choice of its two parents at every gate. Consider an ordinary jump that is disjoint from every jump covering a missing predecessor. Suppressing this one jump must drop the endpoint below $2^{\lambda(n)}$. The number of missing predecessors is unrestricted. A chronological doubling can itself be tested in the unweighted formulation below.

This is the deletion argument from the star-chain research draft with a covering constraint retained. Its proof uses ordinary addition and induction on a least counterexample. It does not require the computer-assisted interval theorem.

## What counts as disjoint

For a chain $1=a_0<a_1<\cdots<a_L=n$, a site $i$ is mandatory if neither chosen parent of $a_i$ is $a_{i-1}$. At any other site leave one occurrence of the predecessor as the ordinary edge. A chronological doubling has two such occurrences. In the weighted formulation mark the site of each chronological doubling and record no jump there. Record the other parent as a jump at every remaining ordinary site, and both parent occurrences at every mandatory site. Parallel occurrences are distinct.

A jump from site $i$ to parent $j$ occupies the integer sites $j+1,\ldots,i$, and its weight $w$ counts the marked sites it occupies. Call a jump **protected** if it occupies any mandatory site. This includes some jumps that start at ordinary gates. A jump $v$ is **clean** if it is unprotected and none of the jumps meeting it is protected. Two jumps meet when they share an integer site. Write $q$ for the number of other jumps meeting $v$.

The path formula for the endpoint counts disjoint families covering all mandatory sites. With $d$ marked sites, each allowed family $J$ contributes $2^{d-\sum_{e\in J}w_e}$ to $n$. Indeed the chosen jumps determine the backward path, and each uncovered marked gate supplies two copies of the predecessor edge.

## The deletion bound

For any clean $v$, suppress its jump by replacing the addition at its source with a copy of the predecessor. Call the new endpoint $n_0$. Suppress $v$ and its $q$ neighbors to obtain a second endpoint $z$. Then

$$
 \ell(n_0)\le L-1,\qquad \ell(z)\le L-1-q,\qquad
 n=n_0+2^{-w_v}z,\qquad 0<z\le n_0\le 2^q z .
$$

For the length bounds, every suppressed gate has a chronological predecessor and exactly one jump. The $q+1$ gates are distinct. Contract the resulting copies. If the recalculated values occur out of order, take distinct positive values up to the endpoint, sorted increasingly. The first occurrence of each value exceeding one is still a sum of two smaller values, so this is an addition chain of at most the asserted length.

Families which omit $v$ give $n_0$. A family which uses $v$ gives a family avoiding $v$ and all its neighbors by dropping $v$; all mandatory sites stay covered. Conversely such a family can always add $v$. This proves the endpoint identity, including the factor $2^{-w_v}$. For the last inequality, project a family counted by $n_0$ to one counted by $z$ by dropping every neighbor of $v$. Each dropped jump is unprotected, so coverage survives. For each resulting family the total relative weight of all extensions is at most $\prod_{e\sim v}(1+2^{-w_e})\le2^q$. The remaining inequalities follow either from the family inclusions or directly from the contracted positive chains.

Suppose $\lambda(n_0)=\lambda(n)=k$. Then $\lambda(z)\ge k-q$, and $z,n_0<n$. If ordinary KS holds for these two smaller targets, the length bounds give

$$
 \nu(n_0)\le 2^{L-1-k},\qquad
 \nu(z)\le 2^{L-1-q-(k-q)}=2^{L-1-k}.
$$

Binary population is unchanged by the dyadic shift in the identity and is subadditive. Thus $\nu(n)\le2^{L-k}$. For a shortest construction of the least violating target this is a contradiction. For a nonoptimal construction the conclusion is the bound with its actual length $L$. For an arbitrary endpoint a single deletion is a certificate if the two smaller targets have the stated bounds.

For a least violating target, put $\Delta=n-2^k>0$. Since $n_0<2^k$, the clean jump contributes $2^{-w_v}z=n-n_0>\Delta$. Also $z\le n_0<2^k$. Therefore $2^{w_v}\Delta<2^k$. This bounds the number of chronological doublings a clean jump can skip in such a representative.

The same condition bounds how many clean jumps can meet one site. No backward path can select two of those jumps. Each accounts for at least $\Delta+1$ paths, counted with their integer multiplicities. If $m$ clean jumps meet, then $m(\Delta+1)\le n$. In particular $n\ge 3\cdot2^{k-1}$ precludes three clean jumps meeting one site in a shortest chain of a least counterexample.

## Testing a chronological doubling

One can instead leave every site unmarked and represent each chronological doubling at index $i$ by the predecessor edge and a second, optional singleton jump occupying site $i$. All weights are zero, the covered families have unit weight, and their count is exactly $n$. The same proof yields $n=n_0+z$. Suppressing a clean singleton means replacing that doubling by an identity. A singleton inside a protected jump fails the hypothesis. Degrees $q$ must be calculated in the chosen representation.

## Two controls

Take the parent-labelled chain

    1 2 3 4 7 14 21 28 49 98 147 294 343

with $4=2+2,\ 28=14+14,\ 49=28+21,\ 147=98+49,\ 343=294+49$. There are two mandatory sites. The last jump, back to 49, is clean. In the weighted version $q=1,\ w_v=2,\ n_0=294,\ z=196$. Indeed $343=294+196/4$, and $294\le2\cdot196$. In the unweighted version $q=3,\ z=49$. The projected endpoint 294 remains above 256 in both versions.

For the role of the hypothesis, take

    1 2 3 4 8 16 19

with $4=2+2$ and $19=16+3$. The jump from 3 to 1 covers no mandatory site itself, but meets **both** jumps from 4 to 2. Suppressing the first jump gives $n_0=18$. Formally removing it and its neighbors in the weighted family sum gives $q=2,\ w_v=1,\ z=2$, hence $18>2^2\cdot2$. In the unweighted version $q=3,\ z=1$ and $18>2^3$. The projection can erase the sole crossing chosen by a family. This is a counterexample to the mass-ratio estimate without the disjointness requirement; the endpoint 19 satisfies KS.

[check_clean_jump.py](check_clean_jump.py) runs under Python 3 with assertions enabled. It checks the endpoint identities, the ratio, the contracted addition chains and both example traces. On all 8,681 live parent-labelled constructions through length seven, it checks 122 weighted and 912 unweighted clean occurrences with at least two missing sites. A seeded second run tests 2,000 parent-labelled chains of lengths 8 through 28 and checks a further 395 weighted and 1,662 unweighted occurrences with at least two missing sites. Counts in the two representations overlap. These finite checks support the implementation; the deletion proof is uniform in the length.
