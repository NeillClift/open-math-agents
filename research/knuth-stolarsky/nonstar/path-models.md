# Knuth–Stolarsky beyond star chains

Research notes, 8 December 2026. Fix a strictly increasing addition chain from 1 to $n$, its $L$ additions, and the two parents used at each addition. Write $\lambda(x)=\lfloor\log_2 x\rfloor$ and $\nu(x)$ for the number of ones in the terminating binary expansion of a positive dyadic rational. We seek the **construction bound**

$$
\nu(n)\le 2^{L-\lambda(n)}.
$$

For an optimal construction $L=\ell(n)$, this is the usual conjecture. A bound with a larger $L$ gives a weaker exponent. Sections 1 and 2 use the [computer-assisted weighted interval theorem in the star-chain draft](../star/README.md). Section 3 uses separate arithmetic certificates. These are research deductions awaiting independent review. The unrestricted conjecture remains open.

## Why the star proof needs to change

Consider $1,2,4,8,9,12,21$, where $12=8+4$ and $21=12+9$. A backward path can jump from 9 to 1 only if it first reaches 9. A path that visits 12 cannot do that. For star chains, disjointness of the chosen jumps guarantees a path. Here the predecessor edge from 12 to 9 is missing.

## 1. Cover every missing predecessor

Use chronological sites $1,\ldots,L$. Call site $i$ mandatory if neither parent is $i-1$. Mark the $d$ chronological doublings at which both parents are $i-1$. Each occurrence of a parent $j<i-1$ gives a jump interval $(j,i]$, weighted by the number of marks it covers. Two equal older parents give two labelled intervals. Let $h$ count mandatory sites and set $f=L-d$. There are $F=f+h$ intervals.

**Path identity.** A backward path is specified by disjoint jumps covering every mandatory site, with multiplicity two at each uncovered mark. To reconstruct the path take the chosen jumps and use predecessor edges elsewhere. Such an edge exists at every uncovered site, and there are two copies exactly at the marks. Hence

$$
B=n/2^d=\sum_{S\text{ disjoint and covering}}2^{-w(S)}.
$$

For an interval graph $H$ let $P(H)=\sum_{I\text{ independent}}2^{-w(I)}$, including the empty selection. Let $X$ be the $k$ intervals touching a mandatory site and $H$ the graph on the remaining intervals. For each disjoint covering choice $J\subseteq X$, delete its neighbors from $H$ to form $H_J$. The identity becomes

$$
B=\sum_J2^{-w(J)}P(H_J).
$$

The interval theorem bounds $\nu(P(H_J))$ by $2^{|H_J|-\lambda(P(H_J))}$, where $|H_J|$ counts vertices. Shifting preserves population, and adding cannot increase the sum of populations. Consequently a sufficient condition at the **original** length is

$$
T:=\sum_J2^{|H_J|-\lambda(P(H_J))}\le 2^{f-\lambda(B)}. \tag{1}
$$

**An all-length corollary.** A chain with exactly one mandatory site satisfies the construction bound whenever at least seven labelled jump intervals cover that site. Put $A=P(H)$. Deleting $m$ vertices loses at most a factor $2^m$ of mass, since each activity is at most one. If there are $b$ covering choices, (1) has left side at most $b\,2^{F-k-\lambda(A)}$. With just one mandatory site $b=k$, and $B\le kA$. Thus $k\,2^{1+\lceil\log_2 k\rceil}\le2^k$ suffices. It holds at seven; for $k\ge8$ the left side is at most $4k^2\le2^k$. This extends to multiple sites when no interval covers two and each has at least seven crossing intervals. Multiply the one-site inequalities: incompatible choices can only reduce the number of joint covers. Zero weights and the length outside these sites are unrestricted.

**An elementary reduction at the opposite end.** Suppose the chain is live (every entry is an ancestor of the endpoint), has exactly one mandatory site $t$, and exactly **three** intervals cover it. Let $p$ be the index of the larger parent of $a_t$. Two of the three intervals are the parent edges at $t$. Liveness forces a later reference to $a_{t-1}$. This uses the third interval. It is the sole reference from after $t$ to the bypassed block $a_{p+1},\ldots,a_{t-1}$, and its step $r$ is $a_r=a_{r-1}+a_{t-1}$.

Every step in the bypassed block is a star addition $a_j=a_{j-1}+u_j$. Because $a_{j-1}\ge a_p$ and $a_j<a_t\le 2a_p$, every $u_j<a_p$. Thus

$$
a_{t-1}=a_p+u_{p+1}+\cdots+u_{t-1},
$$

with every summand already available at $p$. Delete the bypassed block. The step $a_t$ now follows its larger parent and is a star step. At $r$, add $a_p,u_{p+1},\ldots,u_{t-1}$ successively to $a_{r-1}$ to recover $a_r$. The new intermediate values lie strictly between $a_{r-1}$ and $a_r$, and the number of added steps equals the number deleted. All remaining steps are star. This gives a star chain of exactly the original length. For instance $1,2,3,6,7,12,19$ becomes $1,2,3,6,12,18,19$.

The exchange needs only one later reference into the bypassed block. Other later arcs to indices at most $p$ use entries that survive the exchange. Thus a second reference into the block itself is necessary for a genuine obstruction.

**Six crossings also suffice at all lengths.** The two arcs leaving $t$ have combined mass $M=Aa_t/a_{t-1}$. Delete the $m=t-1-p$ bypassed nondoublings from the prefix and append $a_t$ to $a_p$. The resulting star prefix has the common right suffix of the two branches. In units $U=2^{|H|-\lambda(A)}$, its interval bound costs $2^{1-m+\lambda(A)-\lambda(M)}\le1$. This allows the two arcs to count as one. In the remaining six-crossing case, the required binade forces the four other arcs to have full unit cost. The earliest later reference to $a_{t-1}$ can then be paired with another reference to it using a single additional interval. If that pair is too small to attain its next binade, the entire sum is too small to attain the required binade. [Full six-crossing proof](six-crossings.md) · [Separate check of every inequality](six-crossing-review.md)

**Consequence for a possible counterexample.** An optimal chain is live. Two intervals at $t$ are compulsory and at least one later interval must use $a_{t-1}$. The results together leave exactly two crossing counts to investigate, $k=4$ and $k=5$, for an optimal counterexample with a one-site realization. In both cases there must be at least two later references into the bypassed block. With $k=4$ both later crossings must enter that block, and $W=\sum_{I\in X}2^{-w(I)}>2$. With $k=5$, pairing the first two arcs bounds population by $4U$. The target budget is $2^{k-1-\delta}U$ for $\delta=\lambda(B)-\lambda(A)$, so a remaining case requires $\delta=3$. Hence $B/A>4$, which forces $W>4$ and at least four zero-weight crossing intervals. The exchange itself is independent of the computer-assisted theorem.

For the optimal chain

    1 2 3 6 12 13 24 48 96 192 384 768 781 1562 3124 6248 12496 12509

the sole mandatory site is 24. Its two copies of the edge to 12 and the edges from 781 and 12509 to 13 give $k=4$. Here $d=12,\ f=5,\ A=13/8,\ B=12509/4096$. The sharper sufficient condition $b\,2^{h+\lambda(B)-\lambda(A)}\le2^k$ is an equality. It gives $\nu(12509)\le16$ at length 17. All 28 optimal numerical chains for 12509 pass (1) with the recorded parent choices. The scalar inequality was already known for this target. Its significance is that 12509 admits no optimal star chain. [OEIS A079301](https://oeis.org/A079301)

For $1,2,3,6,7,12,19$ the three contributions are $3/2,3/2,7/4$. The termwise bound gives 8 and the budget is 4. The two equal contributions add to 3. Bounding each separately loses this carry. See the [full cover argument and controls](mandatory-cover.txt).

## 2. Replace a minor jump with a complete excursion

Choose a path from 1 to $n$ in the addition graph. Keep any ordered subsequence $v_0,\ldots,v_t$ including both ends. Let $c_{ij}$ count backward paths from $v_i$ whose first earlier checkpoint is $v_j$, counting both edges of an equal-parent addition. Splitting at the first checkpoint gives $a_{v_i}=\sum_{j<i}c_{ij}a_{v_j}$.

Take $d_i=\lfloor\log_2 c_{i,i-1}\rfloor$, $E_i=\sum_{k=1}^i d_k$, and $E_0=0$. Consecutive checkpoints on the path have $c_{i,i-1}>0$. After normalizing by $2^{E_i}$, the recurrence is

$$
Y_i=Y_{i-1}+\sum_{j<i}x_{ij}Y_j,\qquad
x_{ij}=(c_{ij}-\mathbf1_{j=i-1}2^{d_i})2^{E_j-E_i}.
$$

Each $x_{ij}$ is nonnegative. Split it into $\lfloor x_{ij}\rfloor$ unit terms and the powers of two in its fractional part. Give each term $2^{-w}$ one interval $(j,i]$ of weight $w$. If no interval ending at $i$ is selected, the prior prefix is unrestricted. If one such interval is selected, all remaining intervals may end only at or before $j$. This gives exactly the displayed recurrence for independent-set mass. Thus **every addition graph has an exact weighted interval representation** of $n/2^{E_t}$.

With $K$ intervals the star theorem proves the construction bound whenever $K+E_t\le L$. That last inequality can fail. For fixed checkpoints our $d_i$ minimize this cost among $0\le d_i\le\lfloor\log_2 c_{i,i-1}\rfloor$. Increasing any permitted $d_i$ by one halves all activities crossing that step except the reserved consecutive activity $x$, which becomes $(x-1)/2$ with $x\ge1$. Halving cannot increase the number of terms in the prescribed splitting; the exceptional activity loses at least one term. This pays for the increment in $E_t$.

For 21 take checkpoints $1,2,4,8,9,21$. Three pairwise intersecting intervals have activities $1/8,1/2,1$, giving $P=1+1/8+1/2+1=21/8$. Here $K+E_t=3+3=6=L$. Appending $23=21+2$ adds an interval of weight 2 intersecting all three, giving $23/8$ at cost 7.

The [checkpoint checker](check_spines.py) enumerates strictly increasing parent-labelled live graphs at fixed length, retaining those with at least one mandatory site. At length 8 the direct spine test covered 32,166 of 33,135 graphs. Allowing checkpoint subsequences raised this to 33,127. The eight remaining graphs all end at 47 and need cost 9 under this representation. One example is $1,2,3,4,7,11,22,25,47$, using $4=2+2,\ 7=4+3,\ 11=7+4,\ 25=22+3,\ 47=25+22$. The mandatory-site test gives 6 against an allowed 8 on all eight. The two arguments together cover every graph in this census.

At length 9, (1) covered 414,387 graphs, and the checkpoint method covered all 45,180 remaining graphs. The combined test passed on all 459,567 live parent-labelled nonstar graphs. At length 12 the two ungrouped tests both miss the example ending at 317 in the cover notes; grouping equal surviving graphs covers it. These counts concern lengths $L$, not small-step counts.

## 3. Use the allowable minor choices directly

Contract equal-parent doubling gates, retaining their multiplicities on edges. A common form for the remaining $f$ additions is $b_i=2^{\alpha_i}b_{p_i}+2^{\beta_i}b_{q_i}$, with $b_0=1$. Designate one edge major and the other minor. Suppose $q_i\le i-2$ at $i\ge2$. A backward path is determined by the set of indices where it takes a minor edge. These sets have no consecutive indices, even when a major edge also skips indices. Use only sets that actually occur. The family need not be closed under deleting a choice.

Set $\rho_0=0,\ \rho_i=\alpha_i+\rho_{p_i}$, and $g_i=\rho_i-\beta_i-\rho_{q_i}$. Telescoping along a path gives its exponent as $\rho_f-\sum_{i\in J}g_i$. Thus $b_f=2^{\rho_f}P$ where $P=\sum_J2^{-\sum_{i\in J}g_i}$. A trailing doubling raises both the length and the endpoint binade by one and may be removed. Let $D$ count the physical doublings before the trailing factor so that the construction under consideration has length $f+D$.

**All depths, mixed signs, at most two zeros.** Put $S=\sum_i\max(0,-g_i)$. Every nonempty subfamily of nonconsecutive subsets satisfies $\nu(Y)\le2^{f-\lambda(Y)}$ for $Y=2^{-S}P$, even with both positive and negative gaps and two zeros at arbitrary positions. For a chain this yields the original bound whenever $\rho_f+S\le D$. A sufficient check is that the set of negative-gap indices actually occurs as a path choice. That path realizes $\rho_f+S$. For nonnegative gaps the all-major path gives the check automatically. The proof combines estimates uniform in the magnitudes and in depth with a finite carry calculation; the two-zero mixed-sign stage discharged 17,813 residual roots in 60,674 boxes. [Mixed theorem and certificate](zero-gaps/mixed-proof.txt) · [Nonnegative version](zero-gaps/two-zero-proof.txt) · [Separate zero-free signed proof](signed-gaps/signed_path_proof.md)

One optimal nonstar construction with both signs and two zeros is $1,2,4,8,9,16,17,33,66,75,141$. Its five gaps are $(3,0,-1,1,0)$, $\rho_f=4$, and $S=1$, exactly filling $D=5$. The budget condition matters. For $1,2,3,4,7,11$, using $4=2+2$, the best eligible orientation gives $(1,-1,-1)$ and $\rho_f+S=3>D=2$; it charges two negative choices that cannot occur on a common path. The endpoint still satisfies KS.

There is a precise obstruction to simply allowing another zero gap. With weights $(0,4,0,8,0,16)$, take all eight subsets of the zero positions, the seven nonempty subsets of the other positions, and two more choices $\{1,6\},\{3,6\}$. Every set is nonconsecutive. Their sum has integer part 8 and fractional bits at depths $4,8,12,15,16,20,24,28$. It has nine ones and binade 3, exceeding $2^{6-3}=8$. This is a counterexample to the set-family relaxation. It does not supply an addition chain violating KS. Going beyond this boundary requires a restriction on which path families or weights an addition graph can realize, or recovering unused physical doubling budget.

## Earlier bounds for four and five crossings

The [subsequent five-crossing proof](five-crossings.md) settles the five-crossing cases left open in this section and identifies the repeated-use four-crossing case as the remaining one-site question.

At a mandatory site with few crossing arcs, group choices with the same surviving graph before bounding population. For a group with common graph $K$ and total prefactor $Z$, its exact mass is $ZP(K)$; its population is at most $\nu(Z)2^{|K|-\lambda(P(K))}$. This accounts for carries between choices with the same remaining paths. Choices leaving different but overlapping graphs still share paths. Bounding the carries in that shared part could close cases missed by the separate estimates.

There is already a further reduction for five crossings. Suppose two later crossings have weight zero and leave all of $H$. If the usual test has failed we have $B\ge 8\,2^g$, where $g=\lambda(A)$. Pair the initial mass $M$ with one of the two copies of $A$. Their common suffix is unchanged and their left prefix can be constructed from $a_{t-1}$ by adding the two parents of $a_t$ in succession. This gives an interval graph with $|H|+2$ vertices. The two unpaired terms total at most $2A<4\,2^g$, so $M+A>4\,2^g$ and the pair costs at most $U=2^{|H|-g}$. The final two terms are the other copy of $A$ and the last crossing $i$. Their sum is the interval polynomial of $H$ with the actual interval $i$ adjoined. Since $M+A<3A<6\,2^g$, this last sum exceeds $2\,2^g$, and it too costs at most $U$. Together they meet the allowed $2U$. This closes the example ending at 33 in the cover notes. Five crossings with other combinations of surviving intervals are open.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. From this directory run:

    python check_controls.py
    python check_controls.py --depth 9 --quick
    python check_exchange.py --depth 9
    python check_six.py --depth 9
    python zero-gaps/mixed_residual.py
    python signed-gaps/signed_path_controls.py

The exchange check explicitly rebuilds a star chain of the same length, including all 36,063 three-crossing graphs at length 9. The last two commands are arithmetic verification of bounded residual families after uniform analytic estimates. See the [two-zero proof](zero-gaps/two-zero-proof.txt) and [mixed-sign extension](zero-gaps/mixed-proof.txt) for what is included in these finite certificates.
