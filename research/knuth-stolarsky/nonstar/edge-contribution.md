# Every parent edge of a least Knuth–Stolarsky counterexample

8 December 2026. This deduction applies to an arbitrary number of missing predecessors. The proof of the edge bounds uses elementary integer arithmetic. It strengthens the earlier [disjoint-jump deletion lemma](clean-jump-lemma.md), which required that the jump and its neighbors avoid all mandatory sites.

Fix the two parent occurrences at every step of a strictly increasing addition chain $1=a_0<\cdots<a_L=n$. For a live gate $r\ge1$ let $x_r$ count the paths from the endpoint back to $r$, counting parallel edges separately. Select **one occurrence** of parent $j$ at $r$. Its contribution is $D=a_jx_r$. Put $n_0=n-D$. Let $c_i=0$ for $i<r$, $c_r=1$, and propagate these coefficients by the original additions for $i>r$. Thus $c_L=x_r>0$. Let $h$ count the gates strictly after $r$ with at least one zero input coefficient; count a gate with two zero inputs only once. Put $q=r-1-j+h$.

**Edge bounds.**
$$
 0<n_0,D<n,\qquad \ell(n_0)\le L-1,\qquad
 \ell(D)\le L-1-q,\qquad n_0\le 2^qD.
$$

Keep only the other parent at $r$, then recompute. The endpoint becomes $n_0$ by linearity and one addition has been removed. A positive integer straight-line program can be converted to a strictly increasing chain for its endpoint by keeping its ancestors and sorting the distinct positive values. To build $D$, use the original prefix through $a_j$, start the coefficient computation at $a_j$ in place of one, and contract all zero gates and additions with a zero input. At most $j+L-r-h=L-1-q$ additions remain.

For the ratio, let $z_i$ be values in the program with the chosen edge removed and $h_i$ the number of counted gates through $i$, with $h_r=0$. Through $r$, every $z_i\le a_{r-1}$. Thereafter the simultaneous upper bound on all values produced through step $i$ is
$$
 z_k\le a_{r-1}\,2^{h_i}\max(1,c_k)\qquad (k\le i).
$$
If both input coefficients at the new gate are positive, their sum is the new coefficient and the old bound propagates. If either is zero, the sum of their maxima with one is at most twice the maximum of one and their sum. Exactly this gate increments $h_i$. At the endpoint, $n_0\le 2^h a_{r-1}x_r$. The original chain grows by at most a factor two per step, giving $a_{r-1}\le 2^{r-1-j}a_j$. This proves the claim, including for a labelled half of a doubling.

**Necessary condition.** Put $k=\lambda(n)$ and $s=L-k$. If $n_0\ge2^k$, then $\lambda(n_0)=k$ and $\lambda(D)\ge k-q$. The two shorter constructions each have small-step count at most $s-1$. Thus either of the following hypotheses suffices to conclude $\nu(n)\le2^s$: ordinary KS is true for all smaller positive targets, or it is true for all targets with optimal small-step count strictly below $s$. Under either hypothesis, a violation in the specified chain would require
$$
                    a_j x_r\ \ge\ n-2^k+1
$$
for **every** parent occurrence of every live gate. This is a necessary condition on a least counterexample by value, or one at the first violating small-step level. The smaller programs may have more nonstar steps after sorting. The general result by itself does not certify an arbitrary isolated class of two-site constructions.

At a chronological cut $i$, every backward path uses exactly one occurrence $(r,j)$ with $j<i\le r$. If $W_i$ live parent occurrences cross it, their integer contributions sum to $n$, whence
$$
                  W_i(n-2^k+1)\le n.
$$
In particular a live nonstar step $t$ has a cut of width at least four at $i=t-1$: the two inputs of $t-1$ and the two inputs of $t$ all cross it. Thus such a least violation must have $n\le\lfloor4(2^k-1)/3\rfloor$. For two sites, any cut with five live edges strengthens this to $\lfloor5(2^k-1)/4\rfloor$. The bound concerns the endpoint's location inside its binade, with a strict integer correction. It does not assume that two independent solutions of smaller problems can be concatenated at zero cost.

## A direct two-site certificate

Let the only two holes be at $t<s$. Take an ordinary edge $(r,j)$ with $j<t<s<r$. Deleting that occurrence makes the gate a copy of its chronological predecessor. Its deletion leaves a strictly increasing chain after contracting copies: every later surviving gate adds a positive value to its predecessor. The prefix through $j$ is star, and the coefficient program after $r$ is star after contracting all zero-input additions. Thus $D=a_jx_r$ has a **star construction** at the length bound above. If $n_0$ is in the same binade and its shortened two-site chain is covered, subadditivity proves the bound for $n$ without assuming unrestricted KS at smaller targets.

Let $m$ be the smaller crossing count of the two sites. If $m>3$, take $m-3$ eligible shared edges of least total contribution, if available. Each is from strictly after the second site. If that total is at most $n-2^k$, all intermediate deletions stay in the binade. A path cannot use two of these edges, so the contributions being removed do not change. The number crossing each cut drops by one per removal: all rewired later parents previously referring to a contracted gate are still on the far side of the cut, possibly at $s$ itself. At least one cut now has three crossing occurrences. Discard dead vertices. If both holes survive, that live cut has exactly three crossings and the [single-exit exchange](bridge-exchange.md) applies; otherwise use the one-site theorem. Restoring the edges in reverse order proves the required bound at every stage.

**Example.** In $1,2,3,6,7,8,9,16,23,31$ take $8=6+2,\ 9=6+3,\ 16=9+7,\ 23=16+7,\ 31=23+8$. The two holes have six and five crossing occurrences. The two additions of 7 each lie on one path to the endpoint. Removing both gives 17, in the same binade as 31. The three-crossing theorem applies after deletion. For a control in the opposite direction, at target 32 the binade margin is zero, so deletion of a positive contribution never meets this test.

[edge_deletion.py](edge_deletion.py) checks the constructed subchains and ratio inequalities gate by gate. With depth nine the direct shared-edge certificate applied to 56,021 of 133,453 live two-hole parent-labelled graphs. Of these, 473 missed the direct single-exit exchange at both sites. The separate fixed-seed run checked 52,434 parent occurrences including 8,474 at dead gates (the positive-endpoint bounds were checked only for live gates). These are finite verification counts, not the proof.
