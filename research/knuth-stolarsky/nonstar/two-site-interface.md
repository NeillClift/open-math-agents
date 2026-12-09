# Two missing predecessors: joining the two four-crossing sites

**Three missing predecessors, 8 December 2026.** The [three-site proof](three-site-interface.md) gives the construction inequality at arbitrary length for at most three missing predecessors, conditional on the earlier computer-assisted results. A skipped block can be rebuilt even when it contains another missing predecessor. Serial exits and immediate returns then fit the same interval graph. The research proof awaits independent review. Four or more sites remain open.

**Conditional construction theorem, 8 December 2026.** A strictly increasing, parent-labelled addition chain from 1 to $n$, of length $L$ and with at most two additions omitting the immediate predecessor, satisfies
$$
                           \nu(n)\le 2^{L-\lfloor\log_2 n\rfloor}.
$$
This includes the previously unresolved $h=1,\ 3K/2<UQ<8K/5$ band, at arbitrary prefix and terminal lengths. The result uses the project's [computer-assisted star argument](../star/proof.md), the [one-site proof](one-nonstar-step.md), [serial extension](census-series-proof.md) and cited physical reductions. These research proofs await independent review. A shortest chain with the stated property gives ordinary KS at its endpoint. Three or more missing predecessors in a shortest chain are outside the theorem.

The issue in joining the two sites is that the first part can leave *two* values in use. Multiplying separate scalar bounds loses which value was used. Keeping the choice of the older value in a single, ordinary star segment accounts for both uses, including the case in which they are the very same parent occurrence.

## Reaching the two local forms

Remove dead gates if needed. Deleting an unused gate cannot destroy a predecessor edge between two retained adjacent gates that had such an edge originally, so the number of missing predecessors cannot increase. It suffices to prove the bound at the reduced length.

The [last-site theorem](mass-last-site.md) covers shared crossings, or reduces the last site to a doubling past $S=P+u$ with exactly two later uses of $S$. If there is a single-input cut the serial theorem applies. The [left-boundary](mass-last-site.md), [two-side](two-side-closure.md) and [paired](two-live-values.md) reductions leave the normalized one-addition case. Write $U_2=u_2+w_2,\ u_2=w_2+t$, with the first nonstar step at or before $w_2$. The last part consists of $P_2=2^{e_2}U_2,\ s_2=P_2+u_2,\ Z_2=2^{q_2}P_2,\ T_2=Z_2+s_2,\ X_2=2^{d_2}T_2,\ V_2=X_2+s_2$, and the terminal star segment. Here $q_2=h+1=2$ in the previously open band and $e_2,d_2\ge1$. The $q_2$ doublings from $P_2$ are counted starting with $2P_2$ immediately after $s_2$. A terminal return, if present, is $V_2+X_2$ immediately after $V_2$; no subsequent operand precedes $V_2$.

At the first site the [skipped-entry reduction](suffix-layers.md) leaves exactly one skipped vertex. The new [first-crossing proof](first-crossings.md) gives the consecutive entries $p,\ z=p+v,\ 2p$, with no later reference before $2p$ except two injections of $z$. It proves that after the second injection at index $i$ the only possible reference below $i$ occurs at $i+1$. Without that reference the cut is serial. All subsequent gates use entries from $i$ onward. The same proof gives $p/v>(3/4)2^b$, where $b$ is the distance from $v$ to $p$, and $p>3v$. Hence only the first step from $v$ to $p$ can fail to double. Set $u_1=v$. Either $U_1=u_1$ or $U_1=u_1+y$ is that first star addition. In both cases $p=2^{e_1}U_1$ with $e_1\ge1$. The given prefix through $U_1$ is star.

For clarity, the first site's right-side exchanges preserve precisely the boundary values needed here. Up to its first injection the chain doubles from $p$, beginning with the skipped doubling to $2p$. Between its injections the sole possible departure from doubling is immediately after the first injection $Z+z$, and then gives $(Z+z)+Z$. If the injections are consecutive, or only this exceptional gate separates them, the [short star replacements](four-right-normal.md#explicit-replacements) retain the second-injection value and its return (in the consecutive case a return to $Z$ needs only $Z$ and the second-injection value). Every later reference uses surviving values. This removes the first hole. If an exceptional gate is followed by a doubling before the second injection, replace $Z,Z+z,2Z+z$ by $Z,2Z,2Z+z$. The deleted intermediate has no other use, and the input immediately before the second injection is unchanged. This last rewrite changes neither $u_2$ nor the parents of $U_2$: the final first-site injection is at or before $u_2$, because $w_2$ is at or after the first hole and all parents after $u_2$ are at or after that hole. Thus $w_2$ is at least the immediate predecessor of this injection. If $q_1=1$ after these reductions, replace $s_1,2p,2p+s_1$ by $s_1,s_1+p,s_1+2p$, where $s_1=z$. Only $s_1$ and the last of these values are needed later. This again leaves one hole.

We are left with a first block of exactly the displayed second-block form
$$
 P_1=2^{e_1}U_1,\quad s_1=P_1+u_1,\quad Z_1=2^{q_1}P_1,\quad
 T_1=Z_1+s_1,\quad X_1=2^{d_1}T_1,\quad V_1=X_1+s_1 ,
$$
with $q_1\ge2$, $d_1\ge1$. The gate immediately after $V_1$ is $V_1+X_1$ in the nonserial case. The star segment from $V_1$ through $U_2$ contains at least one addition, since $V_1$ occurs no later than $u_2$. Its first return is its only reference to a value before $V_1$. Its last addition uses the minor operand $w_2$ and the major operand $u_2$. If $V_1=u_2$ the segment consists of that one addition: then $w_2=X_1$.

## Keeping the two inputs in the middle

Take the three ordinary interval graphs of the prefix through $U_1$, the middle segment from $V_1$ through $U_2$, and the terminal segment from $V_2$ to $n$. For a star gate $a_j=a_{j-1}+a_l$ with $l<j-1$ use the minor interval $(l,j]$, weighted by the chronological doublings it spans. A choice of pairwise disjoint minor intervals is a backward path taking those minor parents and otherwise following the predecessor. Dividing the path count by $2^{d}$, where $d$ counts the segment's chronological doublings, gives its independent-set polynomial with activity $2^{-\text{weight}}$ per interval. A return at the first gate has weight zero; choosing it exits to the older input. Disallowing it deletes that interval. Disallowing the last minor at $U_2$ gives the output at $u_2$ with the same normalization, since this last addition is a nondoubling.

Write $A$ for the normalized prefix output $U_1$ and $A_0$ for $u_1$. Thus $A_0$ deletes the optional last minor edge ($A_0=A$ if absent). Let $M_{\beta\gamma}$ be the middle polynomial, deleting its first return interval if $\beta=1$ and its last minor interval if $\gamma=1$. The two flags may name the same vertex. Deletion always takes their union. Similarly let $B$ be the terminal polynomial and $B_0$ its value with the first return forbidden. Put
$$
                c_j=2^{-q_j},\qquad x_j=2^{-e_j},\qquad y_j=2^{-d_j}.
$$
Normalize first by the prefix's doubling count and by $e_1+q_1+d_1$. Directly from $X_1=2^{d_1}(2^{q_1}P_1+s_1)$ and $V_1=X_1+s_1$, the normalized $X_1$ and the normalized excess $V_1-X_1$ are respectively
$$
           I=A+c_1(A+x_1 A_0),\qquad J=c_1y_1(A+x_1 A_0).
$$
The initial values of the middle are therefore $(V_1,X_1)=(I+J,I)$ in these units. Input $(1,1)$ gives $M_{0\gamma}$, and input $(1,0)$ gives $M_{1\gamma}$: only the paths entering at $V_1$ survive in the latter evaluation. Including the middle's own doubling normalization, the values at $U_2$ and $u_2$ are consequently
$$
                  H_0=I M_{00}+J M_{10},\qquad
                  H_1=I M_{01}+J M_{11}.
$$
The same calculation at the second site gives the normalized endpoint
$$
             \mathcal P=H_0 B+c_2(H_0+x_2 H_1)(B+y_2 B_0).       \tag{1}
$$
For the one-gate middle both flags forbid the same minor parent and $(M_{00},M_{10},M_{01},M_{11})=(2,1,1,1)$. This is the case where treating the two deletions as independent would change the answer.

## Applying the two-root bound

Use two roots, of weights $q_1,q_2$. Each has a left child of weight $e_j$ and a right child of weight $d_j$. A selected child requires its own root. The left child of root 1 can forbid the last prefix interval. Its right child forbids the first return interval in the middle. The left child of root 2 forbids the last middle interval and its right child can forbid the terminal return. There are no other conflicts involving a special position. Expanding the choices of root 1 yields $I$ for an unused right child and $J$ for a selected right child. Expanding root 2 then gives exactly (1). The middle component is shared as a graph by both expansions. It occurs only once in each monomial.

The first return's initial site and the final minor's terminal site each belong to that interval alone in their respective end of the middle graph. If the intervals coincide, their two extreme sites are distinct. These are precisely the hypotheses of the [two-root interval lemma and checks](interface-roots.md). With $N$ ordinary and special positions together it gives $\nu(\mathcal P)\le2^{N-\lambda(\mathcal P)}$. There are six special positions and one ordinary position per nondoubling addition of the three ordinary segments. Let $E$ be the total chronological doublings in those three segments plus $\sum_{j=1}^2(e_j+q_j+d_j)$. The two blocks each contribute three further additions, to form $s_j,T_j,V_j$. Hence $n=2^E\mathcal P$ and $L=E+N$. A dyadic shift preserves population and translates the binade by $E$, giving the claimed inequality.

For a numerical example, take the labelled construction to $274084810$ in the [first-site checks](first-crossings.md#labelled-checks). It has $K=131072$, $UQ=201343$, and hence $196608<UQ<209715.2$. Its three first-cut population estimates are all 320 against an allowance of 256. The two-root argument covers this construction without using any of those estimates as a successful certificate. No optimality of the example is required.

The [physical replay](physical_middle_check.py) compares labelled integer additions with interval choices, including the shared-gate case. The [first-site replay](first_crossings.py), [separate arithmetic certificates](last-band.md) and [finite role check](census_series.py) test different steps. The proof for arbitrary lengths is the reduction and the interval bound, not extrapolation from those controls.
