# Projecting the full suffix across the last missing predecessor

Fix a live two-site construction with the normalized one-addition boundary. Write $b_0=1,\ldots,b_i=w$ for the prefix, $t=b_j$ for the side input, $u=w+t$, $U=u+w$, $P=2^e U$ with $e\ge1$, and $S=P+u$. The last missing-predecessor gate is $2P$ immediately after $S$. Every subsequent gate uses its predecessor. Let $a$ be the earlier missing-predecessor index. This certificate uses the [serial one-site construction theorem](census-series-proof.md), with its stated dependencies.

Choose any cut $a-1\le k\le i$. Regard $b_0,\ldots,b_k$ as independent inputs. For each $0\le z\le k$, assign input $z$ the value 1 and the others 0, and replay all gates after $k$ with their original parents. Let $c_z$ be the resulting endpoint. Linearity gives $n=\sum_z b_zc_z$. For every positive $c_z$, the replay itself supplies a strictly increasing construction of $c_z$ with at most one missing predecessor:

1. Keep a single initial 1. If $k=a-1$, the first projected gate has value 0, 1 or 2. In the last case append $1+1=2$; otherwise omit the gate. If $k\ge a$, there is no initial exceptional gate.
2. Before the final missing predecessor, each further gate adds a nonnegative operand to its predecessor. While the current value is zero, its first positive value can only copy the available 1. Contract zero and copy steps. Once the running value is positive, every strict increase adds an earlier positive value to the preceding positive value, giving a star addition.
3. At the last missing predecessor, write $w_z,t_z,u_z,U_z,P_z,S_z$ for the projected values. Since $U_z=w_z+u_z\ge u_z$ and $P_z=2^e U_z$, we have $2P_z\ge S_z=P_z+u_z$. If this is a strict increase, append $P_z+P_z$; the positive parent $P_z$ was kept or has an equal retained entry. This is the sole new gate that may omit the predecessor. An equality is a copy. Every later strict increase is again a star addition.

Write $d_z$ for the number of additions retained for $c_z>0$. Append the resulting construction, scaled by $b_z$, to the original prefix through index $z$. Its two serial parts each have at most one missing predecessor. Hence $\nu(b_zc_z)\le 2^{z+d_z-\lambda(b_zc_z)}$. Sum over positive $c_z$ and minimize over the cuts. A sum no greater than $2^{L-\lambda(n)}$ establishes the desired construction bound. The restriction on the cut ensures the extraction above has at most one effective hole; independent star constructions for scalar coefficients give a different test at earlier cuts.

At $n=16,925,236$, use the labelled prefix $1,2,4,8,9,16,32,64,128,256,265,530,1060,1069,2129$, with $t=1069$, $w=2129$. Here $e=2$. After $2P$, double once, add $S$, double three times, and add $S$ again to obtain $V$ with predecessor $X$. The next gate is $V+X$. The five remaining steps add entries at indices $1,1,0,3,3$ relative to $V$, respectively. At cut $k=4$ only the inputs 8 and 9 contribute to the endpoint:

$$
     16,925,236=8\cdot2,033,408+9\cdot73,108 .
$$

The two construction caps total $64+128=192$ against an allowance of 256. The same test gives 96 against 128 for 16,784,664. It misses 1,052,911 (80 against 64) and 8,608,952,040 (320 against 256). Separating the contributions at the saved value can cover these last two examples. These are results on specified labelled constructions; no optimality is asserted.

Run [full_projection.py](full_projection.py) alongside [ancestral_projection.py](ancestral_projection.py). The checker verifies the projected additions, population estimates, exact endpoint decompositions, and the four stated margins. It also checks 216 additional parameter rows.
