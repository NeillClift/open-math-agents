# Removing a singly used bypass in the presence of a second nonstar step

Fix a live, strictly increasing parent-labelled construction $1=a_0,\ldots,a_L=n$. A missing site is a step using neither occurrence of its immediate predecessor. At a missing site $t$ let $p$ be the index of the larger chosen parent. The bypassed block consists of indices $p+1,\ldots,t-1$; write $b=a_{t-1}$ and $m=t-1-p\ge1$. An exit of the block means a **parent occurrence at some gate after $t$** that uses a value of the block. The two parents of $t$ are outside it by definition. Other later edges to indices at most $p$ may occur freely.

**Exchange.** Suppose there is just one exit, and its receiving gate uses its immediate predecessor. Then the entire block can be moved to this gate, preserving length and endpoint and removing at least one missing site. This includes blocks whose *first* gate itself misses its predecessor.

To see why the block can be moved, its unique exit must use $b$, by liveness. Every block value must feed $b$, since all values are live and no other exit exists. Also
$$
                 a_j>a_p\ge a_t/2>b/2 \qquad(p<j<t).
$$
No summation contributing to $b$ can use two block operands: their sum would exceed $b$. Following the one possible block parent backwards from $b$ must therefore visit every block vertex, and visit them in their original reverse order. The first gate of the block uses two inputs of index at most $p$; every subsequent gate adds one input of index at most $p$. This writes $b$ as a sum of exactly $m+1$ available prefix values, with multiplicity.

Delete all $m$ block gates. The step for $a_t$ now uses its immediate predecessor $a_p$. At the unique receiving gate $a_r=S+b$, append the $m+1$ summands to $S=a_{r-1}$ one by one. This replaces one addition by $m+1$, pays exactly for the removed gates, and ends at precisely the original $a_r$. No other consumer loses an operand. Intermediate values increase strictly from $S$ to $a_r$, so every surviving chronological step outside the block keeps its status or gains a predecessor. The revised construction is again live. The same operation also works when $r$ is a missing site and $S+\max(\text{summands})>a_{r-1}$: add the largest summand first, so the replacement is strictly increasing and has at most one missing predecessor at $r$.

**Three crossings at either of two sites suffice.** Count the labelled jumps occupying a site, including each older parent of its own gate. Suppose that there are just two missing sites, and that exactly three jumps cross one of them, $t$. There are two parent occurrences at $t$ and a later use of $b$ by liveness. Thus there is a unique exit and no other later jump to *any* index less than $t$. Its receiver $r$ must be a star step. Indeed, otherwise $r$ would be the second missing site. Its other parent $S=a_j$ is then at index $j\ge t$. If $j<r-1$, the intervening step $j+1$ is star, and both its parents have indices at least $t$, since it has no jump to the left of $t$. Hence $a_{j+1}\ge S+a_t>S+b=a_r$, impossible. This proves the claim. Applying the exchange gives a chain of the same length with at most one missing predecessor, so the [one-site result](one-nonstar-step.md) gives the KS construction bound. The exchange proof itself is elementary; this last implication uses the computer-assisted one-site result.

For example

    1 2 3 4 8 12 16 19 31

has missing sites at $4=2+2$ and $16=8+8$, and the jump $19\to3$ crosses both. The first site has three crossings. Take $12=8+4,\ 19=16+3,\ 31=19+12$. The exchange produces

    1 2 4 8 12 16 18 19 31

with just the missing site at 16. Appending any number of doublings preserves the construction and gives unbounded length. For an example in which the removed block itself starts with a missing predecessor, take $1,2,3,4,5,6,7,13$ with $4=3+1,\ 5=4+1,\ 6=4+2,\ 7=5+2,\ 13=7+6$. The exchange at 7 removes the block consisting of 6 and returns the star chain $1,2,3,4,5,7,11,13$.

The [labelled checker](bridge_exchange.py) verifies the changed parents, strict ordering, preserved length, liveness and endpoint. At length nine it generated 133,453 live parent-labelled chains with exactly two missing predecessors, of which 124,868 had a shared crossing. The general exchange above applied to 117,625 of all these chains and to 109,129 of those with a shared crossing. These counts concern labelled graphs at this length and are not proportions of targets or evidence that the remaining cases violate KS.

The single-site antecedent is the block exchange in the [nonstar notes](README.md) and [its checker](check_exchange.py). The new points here are the liveness proof for a bypass that itself contains a missing step, the proof that the receiving gate cannot be the second hole at three crossings, and the resulting two-site theorem.

## Four crossings at both sites with a single shared occurrence

Let $t<s$ be the only missing sites. If four labelled jumps cross each site and exactly one crosses both, a same-length or shorter realization has at most one missing predecessor.

First suppose more generally that four jumps cross $t$ and **exactly one parent at $s$** has index less than $t$, regardless of how many jumps cross $s$. Write $a_s=Q+j$, where $Q=a_q,\ t\le q<s-1$, and $j$ is the value of that earlier parent. Every step from $q+1$ through $s-1$ is star and increases its predecessor by a positive amount less than $j$, because the whole segment lies between $Q$ and $Q+j$. Each such increase uses an index before $t$. The two parent jumps at $t$ and the reference to $j$ at $s$ leave precisely one more crossing. Hence $q=s-2,\ a_{s-1}=Q+u$ with $u<j$, and $u,j$ are the only later references to values from before $t$. Liveness forces $j=b=a_{t-1}$.

Let $P=a_p$ be the larger parent of $a_t$ and put $C=\max(P,u)$. The original steps from $C$ through $b$ after $C$ are star; in each the smaller operand is at most $P$, since the result is below $2P$. Remove those steps. Their summands $z_i$ are available before or at $C$, and $b=C+\sum_i z_i$. Keep $a_t$ and the existing steps through $Q+u$. If $C=u$, that last value already equals $Q+C$. Otherwise construct $Q+C>Q+u$ with one addition. Then add the $z_i$ successively to reach $Q+b$, which is precisely $a_s$. If $C=u$, the step at $s$ is now chronological; otherwise $C=P$ and the step at $t$ is now chronological. No other consumer used the removed values, and the replacement has at most the original length.

For the stated four/four/one case, if neither parent at $s$ crosses $t$, the shared occurrence comes after $s$ and lands outside its bypass. Of the two later jumps crossing $s$, only one can then use the bypass. Liveness requires that one, and its receiving gate is star since $s$ is the last hole. The single-exit exchange applies. If one parent at $s$ crosses $t$, use the construction just proved. Two such parents would violate the assumption of a single shared occurrence. This exhausts the signature.

In the example $1,2,3,4,5,6,10,11,21,31$, take $4=3+1,\ 5=4+1,\ 6=4+2,\ 10=6+4,\ 11=6+5,\ 21=11+10,\ 31=21+10$. The missing sites are at 6 and 11. The exchange gives $1,2,3,4,6,10,11,21,31$ with $11=10+1$, saving one step. At depth nine all 3,368 labelled graphs with four/four/one passed. The overlapping-prefix construction itself applied to 4,040 graphs; 211 were outside the earlier single-exit implementation. All counts are from the linked checker.

## Two shared occurrences at four/four

Both later jumps across $t$ are then shared. If exactly one parent at $s$ were early, the preceding argument would require a further first-only jump *before* $s$, which is impossible. If neither were early, both shared jumps would be later than $s$ and fall outside its bypass, leaving no exit for its live top. Thus both parents at $s$ precede $t$. In fact $s=t+1$: an intervening first star step would have no permitted old minor and would have to double $a_t$, already exceeding $2b\ge a_s$. The rest of the chain uses the two adjacent values $X=a_t,\ Y=a_s$ and later entries only.

If $X/2^j,Y/2^j$ both occur in the earlier star prefix for some $j\ge1$, truncate that prefix at $Y/2^j$, apply the remaining suffix divided by $2^j$, then double $j$ times. All steps are star, including the first one after $Y/2^j$. The cost is at most the old length, since $Y\le 2^{s-i}a_i$ at the index $i$ of $Y/2^j$. In particular this covers two adjacent older doublings.

Under the additional cut-width restriction $\max_i\#\{(j,r):j<i\le r\}\le4$, counting both parent occurrences at each gate, the aligned boundary values take a particularly simple form. At the cut $t-1$, the two natural parents of $b$ and the two jumps of $X$ exhaust the four places, so the two older parents of $Y$ must both use $b$. Thus $Y=2b$. Put $P=a_{t-2}$; $b< X\le2P$, so the chronological step $b=P+u$ is a nondoubling. At $t-2$ the two natural parents of $P$ and the reference to $u<P$ leave space for at most one parent of $X$ strictly earlier than $P$. Therefore $X=P+v,\ v>u$, with $v=P$ allowed. If $u=v$ were used the chain would not increase.

Besides the halving construction if $v=P$, one can close $v<P$ whenever $2u$ already occurs through $P$. Replace $P,b,X,Y$ by $P,X,2P,2P+2u$. Both boundary values survive, at original length, with a single possible missing predecessor at $2P$. The example $1,2,3,4,8,11,14,19,28,47,66$, using $4=3+1,\ 11=8+3,\ 14=11+3,\ 19=11+8,\ 28=14+14,\ 47=28+19,\ 66=47+19$, has width four and evades both this replacement and the common-halving test. This diagnoses a limitation of those reconstructions, not a KS failure.
