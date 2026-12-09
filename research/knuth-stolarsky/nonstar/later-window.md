# Removing a window of star additions after the first missing predecessor

**New deduction, 8 December 2026.** Choose the least violating endpoint among increasing parent-labelled ordinary chains with at most two missing predecessors, if one exists. In its normalized two-site representative, every window of star gates following the first hole and ending by $P$ satisfies the necessary inequality below. The window may contain arbitrarily long runs of true doublings. A direct construction theorem also applies when gates after the window use only the window start and newer entries. Both arguments use the [serial theorem for one-site factors](https://github.com/NeillClift/open-math-agents/blob/eaa90a4/research/knuth-stolarsky/nonstar/census-series-proof.md) with its stated computer-assisted dependencies.

Use the [two-live-value notation](https://github.com/NeillClift/open-math-agents/blob/eaa90a4/research/knuth-stolarsky/nonstar/two-live-values.md). The final hole makes $2P$ just after $S=P+u$, and every later gate is star. Write $L$ for the length to $n$, $\lambda(a)=\lfloor\log_2 a\rfloor$, and $B=2^{L-\lambda(n)}$. Let the first hole have index $r$. Choose $r\le c<k\le\operatorname{index}(P)$ and put $x=a_c$. Let $D_t$ count true doublings in the window through index $t$, with $D_c=0$, and set $D=D_k$. Let $J$ be the set of its nondoublings. At each $s\in J$ write $a_s=a_{s-1}+v_s$, $v_s=a_{\ell_s}$. The indices $\ell_s$ may repeat or lie inside the window. Put $\delta(a,v)=\lceil\log_2(a/v)\rceil$.

**Window bound.** If $J\ne\varnothing$, a least violation requires

$$
 2^{c-k+\delta(a_k,x)}
       +\sum_{s\in J}2^{\ell_s-k+\delta(a_k,v_s)}>1. \tag{1}
$$

When every $\ell_s\le c$, put $m=|J|$ and $d=\lceil\log_2(a_k/(2^D x))\rceil$. Then $(m+1)2^{d-m}\le1$ excludes the window. In particular, if $a_k\le 2^{D+1}x$, any $m\ge3$ suffices. This covers windows in which every three consecutive gates increase the value by a factor greater than two. The tests only inspect the window and the indices and values of its operands.

**Direct construction theorem.** If all parent indices at gates strictly after $k$ are at least $c$, a left side of (1) at most one proves the bound for the specified construction. No minimality is needed. This hypothesis holds automatically for a window ending at $w$ when $t$ occurs at or after $c$. The original chain is free to use earlier entries throughout the window.

**Decomposition.** Keep all inputs through $c$ in the base, and assign $2^{D_t}x$ to each window entry $t$. This costs $D$ additions. For each $s\in J$ separately, assign zero at indices below $s$, and assign $2^{D_t-D_s}$ at window entries $t\ge s$. Each original cut entry equals its base plus these marker values times the corresponding $v_s$, by telescoping the doubles and increments. For an operand within the window use its full original value as $v_s$. Replay every later labelled gate on each input vector. If the resulting endpoints are $N,C_s$, then

$$ n=N+\sum_{s\in J}v_s C_s. $$

**The base.** Every cut value is at most $a_k/(2^D x)$ times its base, since $a_t/(2^{D_t}x)$ does not decrease. This propagates by addition. The base chain has at most two holes and length at most $L-k+c+D$. Inside the window only its true doublings survive. At the cut the base entries are nondecreasing. All gates thereafter through $P$, and then the gate at $S$, are star. Thus $P_*\ge u_*$ even when $k>\operatorname{index}(w)$. The final missing gate satisfies $2P_*\ge S_*$ and equal values can be contracted. All later strict increases use the last retained value.

Since $J\ne\varnothing$, $a_k>2^Dx$. The strict comparison survives on the star spine to $P$, at its doubling at the last hole, and at every subsequent gate. Thus $N<n$. Minimality gives the construction bound for $N$ and hence

$$ \nu(N)/B\le 2^{c-k+\delta(a_k,x)}. $$

Minimality is within the at-most-two-hole class. Unused gates may be discarded. If a retained gate used its old predecessor, that predecessor must also survive. Discarding dead vertices therefore cannot increase the number of labelled holes. The base need not already have a normalized suffix or minimum length.

Alternatively, under the extra hypothesis of the direct theorem, every surviving window value is generated from $x$ by doubling. After the window every reference to its entries, including those copied from $x$, uses $x$ or a descendant. Hence the base has a serial cut at $x$, with at most the first hole before the cut and at most the last hole after it. The serial theorem gives exactly the same base estimate for an arbitrary labelled construction.

**One increment.** The nonzero marker values at the cut are the consecutive powers of two from 1 through $2^{D-D_s}$. They cost $D-D_s$ doublings from 1. Let $H_s$ count the gates after $k$ with a zero projected parent. At ordinary gates these are copies or zeros. The markers are nondecreasing through the cut and through $P$. Thus $2P_s\ge S_s=P_s+u_s$ at the final hole. An equality can be contracted even if both parents are positive. The retained strict increases construct $C_s$ in at most $D-D_s+L-k-H_s$ additions with at most one hole. The actual prefix through $v_s$, followed by this construction scaled by $v_s$, is a serial product of two at-most-one-hole constructions.

Put $T_s=a_k/2^{D-D_s}$. At the cut every original entry is at most $T_s\max(1,C')$, where $C'$ is its projected value. For entries at or after $s$ this follows from monotonicity of $a_t/2^{D_t}$. Earlier entries are at most $a_s\le T_s$. Addition preserves this ratio at each positive-positive gate. At a zero-parent gate one factor of two suffices, since the sum of the two maxima is at most twice the maximum of 1 and their projected sum. The marker is positive at $k$ and reaches the endpoint by the same spine as above. Consequently $n\le T_s2^{H_s}C_s$. This implies

$$
 \lambda(n)-\lambda(v_sC_s)\le \delta(a_k,v_s)-(D-D_s)+H_s,
 \qquad
 \nu(v_sC_s)/B\le 2^{\ell_s-k+\delta(a_k,v_s)}.
$$

The second inequality applies the serial theorem to the indicated length. Summing proves (1). If $\ell_s\le c$, chronological growth $x\le2^{c-\ell_s}v_s$ bounds each exponent by $c-k+\delta(a_k,x)=d-m$ and gives the uniform tests.

**Example.** Take the prefix

    1 2 4 8 9 16 25 26 52 53 106 107

Here $16=8+8$ skips 9 and $25=16+9$. Starting at 25 the window adds 1, doubles, adds 1, doubles and adds 1. Every three-step interval from 25 increases by more than a factor two. The entire window has $D=2$, $m=3$ and $107<2^3\cdot25$. The sharper index calculation gives $1/4+3/16=7/16$ in (1). The first hole skips only one entry, and neither three-step window spanning that hole from 4 or 8 ends at most twice its start.

Append $w=213=107+106$ and take $t=107$. Every normalized suffix satisfies the direct construction theorem. For a control inside the residual mass band take $e=2,h=1,m=4$ (here $m$ is the suffix exponent), with no return and terminal multiplier $Q=3$. Then $u=320$, $U=533$, $n=534396$, and $K=1024$. Thus $3K/2<1599=UQ<8K/5$, $uQ=960<K$ and $2tQ=642<K$. Other independent results, including the finite-prefix census, can also certify this particular construction.

The [exact arithmetic replay](later_window.py) checks the projections, lengths, ratio bounds and windows ending within the two boundary additions or the run to $P$. On 12,096 labelled windows the prefix inequality passes 1,984 times. These counts include repeated windows with differing continuations. The direct theorem and the least-counterexample restriction follow from the argument above for all admissible lengths.
