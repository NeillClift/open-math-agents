# The middle missing predecessor with a normalized final fork

**Conditional research deduction, 8 December 2026.** A *site* below means a gate whose two specified parents omit the immediately preceding entry. The theorem concerns a particular parent-labelled construction of length $L$. Its population budget is $2^{L-\lambda(n)}$, where $\lambda(x)=\lfloor\log_2 x\rfloor$. It assumes the [two-site construction theorem](two-site-interface.md), including its computer-assisted dependencies.

Let $a_0=1<\cdots<a_L=n$ be live, with three sites. Let $r$ be the index of the middle site. Its larger parent is $p=a_j$, its last bypassed entry is $z=a_{r-1}$, and $b=r-1-j\ge1$. Between $r$ and the final site every addition uses its predecessor. Suppose the final site is the following consecutive part of the chain:

* From an entry $u$ at or after $r$, start with $U=u$, or form $U=u+w$ immediately after $u$ using $w$ at or after $r$.
* From $U$ do $e\ge1$ consecutive doublings to $P=2^eU$, make $P+u$, then $2P=P+P$. This is the final site.
* Every later gate uses its predecessor. Every later reference crossing the middle cut (a use after $r$ of an index strictly below $r$) occurs **at or before $u$**.

The earlier normalized boundary $u=w+t,\ U=u+w$ with $r$ at or before $w$ is included when no edge crosses both sites. The proof does not require $w$ to be the immediate predecessor of $u$. This matters when expanding an addition at $u$.

**Conclusion.** The population fits the budget unless $b=1$ and the middle site has exactly four crossing occurrences. In the surviving case the consecutive values are
$$
                     p,\qquad z=p+v,\qquad 2p .
$$
Exactly two later additions use $z$, and these are all later uses of any entry before $r$. The first site is at or before $p$. Writing $h=j-\operatorname{index}(v)$, we have $p>3v$ and $p/v>(3/4)2^h$. Every step after the first from $v$ to $p$ doubles. These conclusions allow the first site *inside* the initially bypassed block. Such a block is then settled outright.

Write $i_1<i$ for the two uses of $z$. Before $i_1$ all steps after $r$ double. Between $i_1$ and $i$ the only possible departure from doubling is at $i_1+1$, by adding $a_{i_1-1}$. At the exit either every subsequent parent index is at least $i$, or the only later use of an earlier index occurs immediately at $i+1$. Its older operand is $a_{i-1}$, or possibly $a_{i-2}$ if $i=i_1+1$. The former case gives a scalar product with a two-site prefix and a one-site suffix. The separate [serial argument](serial-proof.md) addresses that case. The local reduction itself establishes the two alternatives without invoking a serial theorem.

## The population estimates available at this cut

Call a later use of an index $l<r$ at gate $t>r$ an injection $(l,t)$. Write $k=2+\#\{\text{injections}\}$, $s=L-r-(k-2)$ for the number of internal gates after $r$, and $h_0=r-1+s$, so $L=h_0+k-1$. All injections are chronological.

Start the full scalar replay with 1 at $r$, zero before it, and copy the predecessor at each injection. Denote its endpoint by $C$. Starting instead at an injection $t$ with 1 there and zeros earlier gives its coefficient $T_t$. A positive seed persists by chronological additions to $u$. The protected gate satisfies $2P'>P'+u'$ since $P'=2^e U'$, $U'\ge u'>0$. Thus the projected sequence remains nondecreasing across the final missing predecessor. The same holds for a pair of positive seeds. After contracting zeros and copies the full replay has length $s$; the one-seed replay has length $s-H_t$, where $H_t$ counts internal gates having at least one zero projected parent. Only the final site can fail to be chronological in a contracted replay.

Let $w_t$ count chronological doublings strictly between $r$ and $t$; put $d_t=H_t-w_t$. Each such doubling is counted by $H_t$. The comparison
$$
       2^{-d_t}C\le 2^{w_t}T_t\le C
$$
follows by growth at most two at each zero-parent gate, and by domination at the injection after $w_t$ doublings. More explicitly, after $H'$ counted gates each full value is at most $2^{H'}\max(1,t')$ for its corresponding projection $t'$. The earlier injection coefficient dominates the later one because the earlier seed is positive at the later injection.

Set $A=zC,\ K=2^{\lambda(A)},\ D=2^{h_0-\lambda(A)}$. For a link $(l,t)$ put $Y=a_lT_t,\ Q=2^{w_t}Y,\ c=r-1-l+d_t$. The parent occurrences at $r$ have $T_r=C,\ w_r=d_r=0$. Then $n=\sum Y$ and $Q\le A\le2^c Q$. Append the contracted replay, scaled by $a_l$, to the original prefix through $a_l$. It uses at most $l+s-H_t$ additions and has at most the first and final sites. The two-site premise therefore gives cap
$$
        \nu(Y)\le 2^{h_0-c-\lambda(Q)}\le D .
$$
Each $Y<2K$. If $c>0$ and its cap is $D$, then $Q<2^{1-c}K\le K$.

The following two grouped constructions likewise use at most two sites.

* Form $a_r=p+q$ directly after $p$, omitting the entire bypass. Append the full replay to construct $M=a_r C$ in $j+1+s=h_0-b+1$ additions. Here $A<M\le 2pC<2A$.
* For two later injections $(l,t),(l',t')$ with $t<t'$ and $l'\le l$, append the earlier replay to $a_l$ and add $a_{l'}$ at $t'$. The second injection preserves all later positive supports: the first seed is already positive at $t'$, so replacing its copied positive predecessor by their sum cannot change that support. Length is at most $l+s-H_t+1$. The cap for the pair is $2^{h_0-c+1-\lambda(2^{w_t}(Y+Y'))}$, and $Y\ge Y'$.

If $c=0$, the injection uses $z$, all intervening internal steps are chronological doublings, and no later internal gate uses an index strictly before the injection. In particular $Q=A$. When also $w_t=0$, add the two parents of $a_r$ successively to $z$, carrying this surplus $z$ forward through the intervening injections. Omit the addition of $z$ at $t$. The original value there and every later required value are recovered at the same cost. This removes the middle site.

## Counting the crossings

The [four-, five-, and six-crossing calculation](first-crossings.md#counting-the-crossings) uses exactly these scalar and paired caps. Its arithmetic for a single skipped vertex transfers unchanged. For a longer bypass the following details extend the calculation; they are the physical replacements from the [last-site reduction](mass-last-site.md) used here with two-site caps.

* At seven or more crossings the $k$ single caps suffice since $n<2kK$ and $k2^{1+\lceil\log_2 k\rceil}\le2^k$. Liveness forces some later use of $z$, so $k\ge3$.
* At six crossings the only hard binade is $n\ge8K$, with budget $4D$. The combined term and four later terms are available. Two caps at most $D/2$ suffice. The six-crossing calculation forces $M\ge2K$, all four later caps equal to $D$, and at least one full link ($c=0$), unless the budget already holds. For clarity, equal-weight full links combine by a shift. With $a$ full links of distinct weights, $M<2K$ would imply $n/K<2+2\sum_{\ell=0}^{a-1}2^{-\ell}+(4-a)+{\bf1}_{a<4}\le8$. Here at most one proper link may have reduced cap, and every other proper link is $<K$.
  A later injection with $j\le l<r-1$ cannot now have full cap: $Q\ge2^{-d_t}a_l C\ge2^{-d_t}M/2\ge2^{-d_t}K$ whereas $c\ge d_t+1$. The bypass is therefore used later only via $z$. If it is used once, expand the entire bypass at that use as below. Otherwise its earliest use is full: moving a seed earlier cannot increase $H_t-w_t$, since the later seed newly counts all chronological doublings between the two seeds, and positive support after the later seed can only increase for the earlier one. Pair the earliest use with any later use of $z$. If the scaled pair reaches $2K$, its cap is at most $D$, which suffices. Otherwise, with $x=A/K<2$, $w$ the earliest weight and $m$ uses of $z$, the remaining proper links each contribute $<K$, and $n/K<2x+2^{-w}[x+(m-1)(2-x)]+4-m\le8$ for $2\le m\le4$.
* At five crossings the only hard binade is $n\ge8K$, with budget $2D$. Then $M>2K$ costs at most $D/2$, and at most one of the five masses is at most $K$. For any nested pair of later injections ($l'\le l$), its larger term exceeds $K$, so has zero weight and is proper after the physical exchange above. If both exceed $K$ the pair costs at most $D/2$. Otherwise it costs at most $D$, and the third later term exceeds $K$, is proper of zero weight, and costs at most $D/2$. If no pair is nested, the later lower indices strictly increase, so $z$ is used exactly once.
* At four crossings a unique use of $z$ is handled by the same exchange into the five-crossing case. Otherwise the two later links both use $z$. At three crossings the sole injection uses $z$ and no other bypassed value is used later.

**Two distinct deletion operations.** If the entire bypass has one later use, necessarily of $z$, expand $z$ into at most $b+1$ summands available through $p$. Every bypassed value lies in $(p,2p)$ and thus has at most one parent greater than $p$; following that parent expands at most $b$ gates. Remove the bypass and make $a_r$ immediately after $p$. At the distinguished injection, add the summands successively to its predecessor. This costs at most the original length and leaves at most two sites, even when the first site lay in the bypass.

If $z$ is used only once but other bypassed vertices may have later uses, delete just $z$ and add its two original parents successively at its one injection. The middle gate becomes chronological, or its crossing count increases by exactly one. The replacement occurs no later than $u$, retains $u,U$, and the unchanged older parent $w$, when present, is still at or after the middle gate. It creates no further hole. Removing an additional dead gate is unnecessary; for this intermediate construction every retained gate is still used, since both parents of the removed $z$ are reused at its split injection. Thus the five-crossing case may appeal to six, and the four-crossing case may appeal to five. No induction in the reverse direction is used.

## Why a surviving bypass has length one

In the four-crossing case only $4K\le n<8K$ requires work, and the budget is $2D$. If the nested cap for the two uses of $z$ costs at most $D$, it fits with $M$. Otherwise their total mass is $<2^{1-c-w}K\le K$, since $c=w=0$ was exchanged. Therefore $M>3K$ and
$$
                       3K/2<pC<2K .
$$
The initial grouped term costs at most $D/2^b$ by its length $h_0-b+1$ and binade at least $\lambda(A)+1$. For any prefix operand $a_l$ through $p$, the cap for $a_l C$ is at most $D/2^b$: this is exact for $pC$, and stepping back $j-l$ positions loses at most $j-l$ binades. The cap for $a_l T_t$ is no larger, by the scalar comparison. Expand each of the two uses of $z$ into its at most $b+1$ prefix summands. Their combined caps and $M$ cost at most $(2b+3)D/2^b$, which fits $2D$ for every $b\ge2$. This proof covers nonchronological gates inside the bypass as well as star gates. When the bypass is star, the independent [layer proof](suffix-layers.md) also transfers, because its base and each layer-scaled prefix retain at most the first and last sites.

For $b=1$ each prefix operand through $p$ thus has cap at most $D/2$ with either later seed. If $z$ is the first site, its parents $Q,W$ both precede $p$. Equal parents give only one shifted term per injection. Otherwise take $W<Q$, so the index of $W$ is at most $j-2$. If its cap for the full seed were $D/2$, then $p/W>(3/4)2^{j-\operatorname{index}(W)}$. Indeed full cap means $\lambda(WC)=\lambda(A)-(j-\operatorname{index}(W))$, while $pC>3K/2$. Any nondoubling at distance two or later from $W$ satisfies $a_d\le a_{d-1}+a_{d-2}\le3a_{d-2}$; all other steps grow by at most two. The strict inequality would force $p$ to double its predecessor, making both $Q,W\le p/2$, contrary to $z>p$. Thus $W$'s cap is at most $D/4$. With the two expansions and $M$ the cost is at most $2(D/2+D/4)+D/2=2D$.

It remains that $z=p+v$ uses its predecessor. Since $zC<2K,\ pC>3K/2$, we have $p>3v$. Again the two expansions suffice unless the prefix cap for $vC$ is $D/2$. Full cap forces $p/v>(3/4)2^{j-\operatorname{index}(v)}$ by the binade calculation just used. Hence all steps after the first from $v$ to $p$ double, in particular $p$ itself doubles since $p>3v$. Finally $qC=M-pC>K>pC/2$. As every earlier value is at most $p/2$, the only possible second parent is $q=p$.

### An independent bound for wide bypasses

There is also a shorter proof for $b\ge3$ which does not count crossings. For each skipped gate, label one larger parent as its primary parent (either occurrence in a tie). Follow primary parents inside the bypass until the first prefix operand $Q\le p$. At that first skipped gate the sum exceeds $p$, so $Q>p/2$. Every other parent encountered, denoted $v_s$ for gate $s$, is a prefix operand through $p$: two operands exceeding $p$ could not sum to a skipped value $<2p$. Thus each skipped value is its anchor $Q$ plus exactly the $v_s$ on its primary-parent path. Different skipped entries can have different anchors.

Replace each skipped entry by its anchor, keep $a_r$ and all values through $p$, and replay to $N$. For each $s$ project 1 onto all skipped entries whose primary-parent path visits $s$, zero onto the other cut entries, and replay to $c_s$. Linearity gives $n=N+\sum_s v_sc_s$. The base uses $L-b$ additions with at most two sites. Each original skipped value is strictly less than $4Q$, so $n<4N$. With $B=2^{L-\lambda(n)}$ the base costs at most $2^{2-b}B$.

For a nonzero $c_s$, let $H$ count post-$r$ zero-parent gates in this indicator replay. After contracting zeros and copies, append its construction scaled by $v_s=a_l$ to the prefix through $l$, using at most $l+L-r-H$ additions and at most two sites. As in the [layer proof](suffix-layers.md), every actual cut value is at most $2p$. At a gate with two positive projections the comparison propagates by addition; a zero-parent gate costs a factor two. Thus $n\le 2p\,2^H c_s\le 2^{1+j-l+H}v_s c_s$, and the cap for this term costs at most $2^{-b}B$. The whole cost is at most $(b+4)2^{-b}B$, sufficient for $b\ge3$. If every anchor is $p$, the stronger $n<2N$ gives $(b+2)2^{-b}B$, sufficient already at $b=2$. The crossing proof above also settles $b=2$ with different anchors.

## What can cross the outgoing boundary

Both later single caps must equal $D$, since otherwise $M$ and the two singles fit $2D$. Use the projection starting at the second injection $i$. Full cap and $zC>3K/2$ imply $C/T_i>(3/4)2^{H_i}$. Let $m$ count internal gates strictly between $r$ and $i$, let $B_i\le2^m$ be the full replay at $i$, and put $a=H_i-m$. A later zero-parent gate is chronological, with older parent before $i$. Both inputs of the final hole have positive projection. Its older operand at any zero-parent gate has full value at most $B_i$. Consequently $C/T_i\le(a+1)B_i$: two positive parents preserve the largest ratio to date and a zero-parent gate increases it by at most $B_i$ divided by its positive projected predecessor. Thus $a\le1$. If $a=0$ this is the scalar cut. If $a=1$, the older operand must be used at $i+1$, since a later use would have projected predecessor at least two, giving $C/T_i\le3B_i/2$; at this return its older operand has full value $>B_i/2$.

In both cases $B_i>(3/4)2^m$. Every internal gate through $i$ doubles in the full replay, since the first failure on a sequence of powers of two would lose a factor of $4/3$. Repetitions of a full value are only the two injection copies. Thus the prior physical doublings and the return indices are precisely those in the statement. The proof gives the budget or this local structure; a physical middle site which unconditionally has the latter structure need not approach a KS violation.
