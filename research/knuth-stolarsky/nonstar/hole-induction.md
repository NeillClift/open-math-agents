# Induction on the number of missing predecessors

**Lean verification, 9 December 2026.** The [unrestricted theorem](../lean/KnuthStolarsky.lean) now follows from the [protected-prefix descent](../lean/PhysicalJoin.lean) and the [marked interval bound](../lean/MarkedInterval.lean). The formal proof permits the internal representation of an absorbed addition to change while preserving the two values read by the suffix at their exact gate positions. The dated argument below is the manuscript precursor.

**Research deduction, 8 December 2026.** Assume the [marked interval inequality](interface-roots.md) for its stated class of finite graphs, including its zero-root case. Then every strictly increasing parent-labelled addition chain from 1 to $n$ with $L$ additions satisfies

$$
                  \nu(n)\le 2^{\,L-\lfloor\log_2 n\rfloor}.
$$

Thus the proposed graph theorem suffices for unrestricted Knuth–Stolarsky. The new part is an induction with no upper bound on the number of missing predecessors. The graph theorem and its computer-assisted dependencies are research proofs awaiting independent review. This note does not give a Lean verification. The reduction can be checked separately: if the displayed inequality fails for a physical chain, it fails for a chain assembled entirely from the ordinary portions and ordered blocks described below.

## The induction hypothesis

A *hole* is an addition whose two chosen parent occurrences omit the immediately preceding entry. A repeated parent counts twice for crossings and once as an addition. Write $D_h$ for the displayed construction bound for **every** length and every labelled chain with at most $h$ holes. Deleting gates unused by the endpoint preserves every original predecessor edge between retained gates and can only strengthen the length bound. Assume the input live.

For $D_0$, the [star-chain path identity](../star/proof.md) represents the endpoint by an ordinary interval graph. Now suppose $D_{h-1}$ and consider a chain with exactly $h$ holes. If a rewrite constructs the same endpoint in at most the original length with fewer holes, $D_{h-1}$ finishes that branch immediately. No suffix invariant is needed for the rewritten chain in that case. Only operations which continue at rank $h$ require protection.

## What is kept on the right

Process the remaining holes from right to left. At the start of a pass the last $t$ holes have **actual** labelled blocks of the form

$$
 P=2^e U,\quad z=P+u,\quad Z=2^q P,\quad T=Z+z,\quad X=2^dT,\quad V=X+z .
$$

Here $U=u$ or $U=u+w$ immediately after $u$, $e,d\ge1,\ q\ge2$. In the optional case $w<u$. The $q$ doublings begin with the hole $2P=P+P$ immediately after $z$; the other indicated doublings are chronological. A block's only possible later use of a vertex below $V$ is an immediate return $V+X$. Cuts and inequalities between entries below refer to their order in the labelled program.

The precise invariant consists of the following statements.

1. The suffix has those $t$ ordered blocks with ordinary star portions between them and after them. At the joins, $V_j\le u_{j+1}$. A portion leaving $V_j$ can use $X_j$ only in its first gate. If the optional $w_{j+1}$ precedes $V_j$, its use is that very return: $u_{j+1}=V_j,\ w_{j+1}=X_j$. A pure next input can equal $V_j$ and the portion can be empty.
2. For the first protected block all unprocessed holes lie at or before $u$ and, if present, at or before $w$. After its gate $U$, all later operands are at or after $u$. This follows from its core and from the suffix-wide return rule at $V$. In particular nothing from the unprocessed prefix can newly enter a distant protected block.
3. Ordinary gates *leading to* $u$ have not been frozen. Their number, and the adjacency of the optional $w$ to $u$, need not survive a rewrite. The protected addition in that case is $U=u+w$ immediately **after** $u$.

The empty suffix satisfies the invariant. At a pass let $r$ be the rightmost unprocessed hole. Every use after $r$ of a parent from strictly before $r$ is chronological; call it an injection. For a nonempty suffix every injection is at or before its first $u$. This includes injections at the gate producing $u$ or $w$. With an empty suffix every gate after $r$ is chronological.

## Why the population estimates apply at every rank

Use the [middle-cut calculation](three-site-middle.md) at $r$. Mark $r$ by a unit and suppress all injections to obtain its coefficient $C$. To mark an injection at $i$ instead, start with zeros and introduce its unit there. Contract copies and zero gates. Before the first protected block a positive seed persists through ordinary gates. In that block its values satisfy

$$
 U'\ge u'>0,\qquad P'=2^eU'>u',\qquad 2P'>P'+u'.
$$

The hole is therefore a strict addition in the projected program. Its two parents are positive. The seed stays positive and nondecreasing from there to the next block's $u$, since $V_j\le u_{j+1}$ and all intervening gates are ordinary. Induction along the protected blocks proves the same facts for every block. This works for the full seed, a single injection, and a nested pair: at the second injection the earlier seed is already positive, and adding the other physical prefix operand does not change any later zero/nonzero status. The two parents at a later protected hole are never responsible for an unaccounted zero-parent gate after a seed.

There are $h-t-1$ holes before $r$. Every scalar bound used in the crossing calculation retains a prefix ending strictly before $r$ and appends a full, single or paired replay with at most $t$ holes. The initial grouped term makes the old $a_r$ immediately after its larger parent and then appends the full replay. This extra gate is star. The same count applies after expanding a skipped input into prefix operands. All these bounds therefore follow from $D_{h-1}$, even if neither the retained prefix nor the replay is a shortest construction. In particular if $s$ counts internal gates after the cut, $H_i$ is the number of zero-parent internal gates in the marked replay, and an injection takes the operand $a_l$, its term has a construction of length at most $l+s-H_i$. A nested second injection with a weakly earlier source costs at most one more gate.

All subsequent numerical crossing estimates use just these caps and the same physical length and growth ratios. At seven or more crossings the single caps fit. The six- and five-crossing arguments use the grouped pair and nested caps. Three crossings permit whole-bypass removal. At four crossings the unresolved case forces consecutive

$$ p,\quad z=p+u,\quad 2p,\qquad p>3u. $$

Exactly two later injections use $z$ and there is no other later reference across $r$. If $b$ entries were skipped, the hard four-crossing expansion costs at most $(2b+3)D/2^b$ against $2D$, so $b\ge2$ is settled even with earlier holes in the bypass. For $b=1$ a missing predecessor at $z$ is also settled by the two-older-parent estimate. The surviving left growth is $p/u>(3/4)2^{\operatorname{index}(p)-\operatorname{index}(u)}$. At the second injection, $i$, the full/marked ratio forces either no later operand below $i$, or exactly one at $i+1$. This is a statement about the **entire suffix**: the ratio is taken at the final endpoint, not merely at the entrance to the next protected block. The detailed [cap audit](rank-cut-audit.md) and [crossing proof](three-site-middle.md) give the counts and constants. The following are all the physical changes used by this induction.

## Audit of the rewrites

| Rewrite | What survives | Why the induction proceeds |
|---|---|---|
| Full link of weight zero | Add the two parents of $a_r$ successively to the last skipped value $z$, then omit the injection of $z$. At that injection the original running value is recovered. Every later internal gate avoids the changed earlier values. | Removes the active hole. Later injections use the original prefix inputs; the lower-rank theorem applies. |
| Whole skipped block used only once | Expand its last value along its unique parent above $p$. With $b$ removed gates there are at most $b+1$ prefix addends to insert at the one use. | $a_r$ now follows its parent $p$; length does not increase and a hole disappears. |
| Only the top skipped value $z$ is used once | Delete $z$; at its injection $i$ replace the addition by two successive additions of the original parents of $z$. The second output is exactly the old $a_i$. All other retained outputs keep their original values. | Either $r$ becomes chronological or a hole at $z$ is removed, or the crossing count at $r$ increases by one. In the last case reapply the calculation at $r$ with the same protected suffix. |
| Consecutive injections; or just the exceptional interior addition between them | The [explicit right-side replacements](four-right-normal.md#explicit-replacements) keep the second output $V$ and whatever the continuation needs at the immediate return, including the alternative older input when the injections were consecutive. Later gates use only $V$ or newer values. | Each replacement removes the active hole at the same or shorter length. It can change how a later boundary value is made. |
| Exceptional interior addition followed by a double | With old entries $Z,T=Z+z,W=T+Z$, replace $T$ by $2Z$ and make $W=2Z+z$. $W$, the second-injection predecessor $X$, and its output $V$ retain their values and labels as continuation inputs. | Same rank. The first stretch of doubles lengthens by one; the exceptional interior addition disappears. |
| First injection immediately after $2p$, once the injections are separated by ordinary doubles | Replace $z,2p,2p+z$ by $z,z+p,(z+p)+p$. Only $z$ and the last of these values are needed by the suffix. | Removes the active hole. The remaining canonical case has $q\ge2,\ d\ge1$. |
| First step after $u$ omits $u$, or an earlier hole occurs in the interval $(w,u]$ of an optional input | The [inlet exchanges](ingress-exchange.md) retain $P,z$ or $u,U$, respectively. They follow at most one bypass parent at each expanded gate, even when the bypass contains several holes. All external reads are preserved. | A hole disappears. It is legitimate for a protected block to lose its literal syntax here. |

Two rows require a same-rank argument. In the **single-use split**, the deleted $z$ is strictly before $r$. It cannot be a protected input. No insertion is after the nearest protected $u$. Even when $i=u$, the two inserted gates finish at the old value of $u$ and the very next original gate still uses the correct parents. If $i=w$, all later reads refer to the second inserted output. All later core and join edges are identical under this relabelling. In particular a protected $U=u+w$ does not require $w$ to remain the immediate predecessor of $u$. The same-rank invocation is used only from crossing count four to five or five to six. Six is settled without another such invocation.

In the **interior absorption**, the removed $T$ was used by $W$ alone. Between $W$ and the second injection there is at least one doubling, so $T<X<V$. After $V$ the only possible earlier read is the immediate return to $X$. In particular $T$ cannot be the optional $w$ of a later block. If the next protected block touches this one, its read across $V$ uses the retained $X$. Absorption ends before $V$, and $V\le u_{\rm next}$ because both injections are at or before that input. This preserves the entire protected suffix and the absorption is done only once for this active fork.

## Advancing the induction

Apply the strict left growth bound. Any nondoubling at least two gates after $u$ has two-step growth at most three; all other steps grow by at most two. Thus the input to the new block is pure or has a single initial gate before its ordinary doublings. In the optional chronological case that gate is $U=u+w$ and the strict bound gives $w>u/2$. If an unprocessed hole lies in $(w,u]$, the only later reads reaching below $U$ are those allowed by the new block. The inlet exchange applies: liveness and $u<2w$ force a single path above $w$, and the exchange removes its first hole even if another hole lies inside its bypass. If the initial gate itself omits $u$, the other inlet exchange removes that hole. In the surviving case all remaining holes are at or before $u$ and the optional $w$.

We can now put this block at the front of the protected suffix. At its exit the only possible read below $V$ is the immediate return from $X$. The nearest pre-existing block starts with $u_{\rm next}\ge V$. If its optional older input is below $V$, the very gate using it must be that immediate return, so $u_{\rm next}=V$ and its older input is $X$. If the pure input equals $V$, the connecting piece is empty. This establishes every part of the invariant with $t+1$ protected holes. With an empty old suffix, the same exit rule describes the terminal star portion. Each successful pass increases $t$. The bounded crossing-count reruns and the single absorption cannot create a cycle. Consequently the process either invokes $D_{h-1}$ (or meets the numerical budget directly), or protects all $h$ holes in finitely many passes.

## Closing at arbitrary rank

When all holes are protected the prefix, intervening pieces and tail are ordinary star programs apart from the explicitly allowed boundary choices. With previously normalized input values $H,H_0$ at $U,u$, put $c=2^{-q}$, $x=2^{-e}$, $y=2^{-d}$. After scaling the block by $2^{-(e+q+d)}$ its true outputs $(V,X)$ are

$$ (I+J,I),\qquad I=H+c(H+xH_0),\qquad J=cy(H+xH_0). $$

Every path in the next piece receives $I$. Those entering at $V$ receive $J$ as well. If $M_{ab}$ is its ordinary interval mass with first return forbidden when $a=1$ and last minor forbidden when $b=1$, its two output choices are $I M_{0b}+J M_{1b}$. A missing mark has no effect and coincident marks delete one interval. The empty piece has all four masses equal to one. Iterate this linear identity for every block, beginning with the ordinary prefix and ending with the actual terminal output. Each block contributes a root of weight $q\ge2$ and children of positive weights $e,d$. Their selections constrain only the two adjoining end intervals. At a join the return's first site belongs to that return alone, and the final minor's terminal site belongs to that minor alone. When the two are the same gate these two sites remain distinct. This is exactly the class in the [marked interval inequality](interface-roots.md); it allows arbitrary finite numbers of roots.

For $m$ ordinary nondoublings, let $N=m+3h$ count the positions of the graph. Let $E$ count the ordinary doublings and the $\sum_j(e_j+q_j+d_j)$ doublings within blocks. There are exactly three additional gates per block, forming $z,T,V$. Hence $L=E+N$ and $n=2^E\mathcal P$ for the resulting graph mass. The interval inequality $\nu(\mathcal P)\le 2^{N-\lfloor\log_2\mathcal P\rfloor}$ gives $D_h$. This completes the conditional induction. Taking a shortest chain gives $\ell(n)\ge\lfloor\log_2 n\rfloor+\lceil\log_2\nu(n)\rceil$. If a definition allows unsorted straight-line programs with repeated positive entries, keep ancestors of $n$, merge equal values using any retained decomposition and sort the distinct values. Each selected sum still has two strictly smaller available operands. This cannot increase the length; preserving the original hole count in this final translation is unnecessary.

One can isolate the reduction from the graph conjecture entirely. If any construction violates the bound, choose a violating construction with the minimum number $h$ of holes. A rank-zero witness is already an ordinary piece. Otherwise minimality supplies $D_{h-1}$ at all endpoints. Any cap or hole-removing rewrite would contradict the starting violation, so the right-to-left passes must end with a physically realizable violating marked graph. This last assertion uses the crossing calculation and the rewrite argument, but does not use the finite interval verifier.

## Examples showing why the invariant is phrased this way

* In $1,2,3,6,7,12,24,31,48,96,127,254,285$, use $7=6+1$, $12=6+6$, $31=24+7$, $48=24+24$, $127=96+31$, $285=254+31$. Remove 7, make 12 directly after 6, and replace $24,31$ by $24,30,31$. This retains the same endpoint and length and removes one of the two holes. The old consecutive triple $24,31,48$ at the other hole has ceased to be consecutive from $24$ through $48$. This is harmless only because the total hole count fell.
* Even the labelled inlet of a fully normalized **later** block can disappear. Double to 16, then take $17,32,64,81,98,179$, using $17=16+1$, $32=16+16$, $81=64+17$, $98=81+17$, $179=98+81$. Follow with $358,456,716,1432,1888,3776,4232$, using the saved 98 at 456, the hole $716=358+358$, and 456 at both 1888 and 4232. The later block's labelled inlet is $179=98+81$. The consecutive-injection return rewrite replaces the six entries after 16 through 179 by $32,48,49,98,147,179$, using $49=48+1$ and $179=147+32$. The old operand 81 is gone. The values 98 and 179 still supply the whole remaining computation, at the same length. The first hole has disappeared. Any number of further normalized blocks can be appended.
* In $1,2,4,5,6,8,9,14,20,34,68,88,136,272,360,720,808$, use $6=5+1$, $8=4+4$, $9=8+1$, $14=9+5$, $20=14+6$, $34=20+14$ and $136=68+68$. The unique use of 6 is precisely the protected input $u=20$. Delete 6 and split that use into $19=14+5$ and $20=19+1$. The count at 8 goes from five crossings to six. The old $w=14$ no longer immediately precedes $u$, but the labelled $U=20+14$, its outgoing fork, the endpoint 808 and its length all survive. The examples test preservation without assuming their cheap scalar tests fail.

The [rewrite controls](rank_rewrites.py) and [arbitrary-rank graph replay](rank_graph_check.py) are reproducible finite checks, independent of the induction in $h$. The most important separate review target is the [marked-graph transfer to the finite interval verifier](interface-roots.md#why-the-finite-checks-carry-over), together with the [star verifier](../star/check_interval.py). A successful run of either replay does not certify that transfer.

Run from this directory with Python 3 and assertions enabled:

    python rank_rewrites.py
    python rank_graph_check.py
    python interface_roots.py
    python census_series.py
    python ../star/check_interval.py

The first program checked 1,944 labelled programs with up to 12 protected blocks, including 648 double reruns from four to five to six crossings. The second independently recovered endpoint and length on 1,266 labelled chains at ranks 0–12, 16, 32 and 64. One had 63 coincident interfaces. The existing star and marked-role verifiers reproduced 392,984 light spectra, 27 traces requiring exact layouts, 20 single active placements and zero disjoint pairs of placements. The combinatorial argument that these cases suffice remains a separate dependency. The [original problem statement](https://lefttosolve.com/p/oeis-a003313) includes the ordinary shortest-chain formulation.
