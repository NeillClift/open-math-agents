# Three additions near the first missing predecessor

Use the labelled two-site chain of [the projection proof](suffix-layers.md). Its first nonstar step has index $r$ and larger parent $a_j$. Write $w=a_i$. Assume the one-nonstar construction bound with its stated dependencies.

**Window lemma.** Choose $c\le j,\ r\le k\le i$. If $k-c\ge3$ and $a_k\le2a_c$, the construction bound holds for arbitrary prefix and suffix lengths.

Put $x=a_c,\ b=k-c,\ A=2^{L-\lambda(n)}$. At ordinary gates in the window choose the predecessor; at $r$ choose the larger parent. The chosen parent is at least $x$. The other operand $v_s$ is at most $x$, since the gate is at most $2x$. Following chosen parents reaches $x$. Each new entry is $x$ plus a sum of separately labelled increments, each appearing zero times or once. Equal numerical increments may have separate labels.

At the cut after $k$, keep the values through $c$ and replace all $b$ new entries by $x$. For each increment $s$, separately put a 1 on the cut entries whose chosen path includes $s$, and a 0 on the others. Propagate all remaining gates. If $N$ is the base endpoint and the $C_s$ are the indicator endpoints, linearity gives $n=N+\sum_s v_s C_s$, with both live values propagated together. The base erases $b$ gates, starts again at $x$ and has at most the final nonstar gate. Comparing each original cut input with its base gives $n\le2N$. Its population costs at most $2^{1-b}A$.

For $C_s>0$ write $v_s=a_l,\ l\le c$. Let $H$ count post-cut gates with a zero projected input. Contract the zero and copy gates, retaining the initial 1. Each strict increase is star except possibly the last hole. At that hole $P'\ge2u'$, so $2P'>P'+u'$ whenever $P'>0$; if $P'=0$ both vanish. Append this projection scaled by $v_s$ to its star prefix. The length is at most $l+L-k-H$ with at most one nonstar gate.

All original values at the cut are at most $2x$. After $H'$ zero-input gates each original value so far is at most $2x\,2^{H'}\max(1,C')$, where $C'$ is its projection. Addition propagates the bound for two positive inputs and one factor of two suffices at a zero input. Hence $n\le 2x\,2^H C_s\le2^{1+c-l+H}v_sC_s$. The construction just given bounds each population by $2^{1-b}A$. Summing the base and its increments costs at most $(b+1)2^{1-b}A\le A$.

**Consequence.** The [skipped-entry theorem](suffix-layers.md) leaves only $j=r-2$. An unsettled construction must have $a_r>2a_{j-1}$ if $j\ge1$, and $a_{r+1}>2a_j$ if $r+1\le i$. Use respectively the windows $(j-1,r)$ and $(j,r+1)$. The [integer replay](crowded_window_check.py) checks the individual contributions and budgets on labelled chains.
