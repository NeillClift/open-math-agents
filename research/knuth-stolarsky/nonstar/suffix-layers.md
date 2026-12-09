# Collapsing the prefix skipped by the first nonstar addition

**Construction theorem.** Fix the parent occurrences in a strictly increasing addition chain with two nonstar steps. Use the [normalized one-addition suffix](one-side-growth.md): at index $i$ the chain reaches $w$, then constructs $u=w+t$ from an earlier $t$, $U=w+u$, $P=2^eU$, $S=P+u$, and $2P$ immediately after $S$. The latter is the second nonstar step. Here $e\ge1$, and all subsequent gates use the immediate predecessor. The first nonstar step occurs at or before $w$. Let its index be $r$, let its larger parent be $p=a_j$, and put $b=r-j-1$. If **at least two entries lie strictly between the larger parent and the first nonstar step**, so $b\ge2$, then
$$
                         \nu(n)\le 2^{L-\lambda(n)}.
$$
Both prefix and suffix lengths are arbitrary. The only external premise is the [one-nonstar construction theorem](one-nonstar-step.md) and its stated dependencies. The proof works for both possible parents of a doubling and permits $t$ anywhere before $w$, including in the skipped block.

**Split the two live values simultaneously.** Write the skipped entries as $z_1,\ldots,z_b$, with $z_0=p$. All additions before $r$ are star. Therefore $z_s=z_{s-1}+v_s$. We have $z_s<a_r=p+q\le2p$, so $v_s<p$; each $v_s=a_{l_s}$ is an available entry strictly before $p$. At the cut immediately after $r$, keep the values through $p$ and the value $a_r$, but replace every $z_s$ by $p$. Replay all the later parent choices. Call the resulting endpoint $n_*$.

For each $a=1,\ldots,b$, place a 1 on precisely the cut entries $z_a,\ldots,z_b$ and a 0 on every other entry through $r$. Replay those same later gates and call the endpoint $c_a$. This propagates both boundary values $w,t$ from the same cut. At the cut the base values plus $\sum_a v_a$ times the indicator values reconstruct each entry exactly. Addition preserves the identity all the way to the endpoint, so
$$
                        n=n_*+\sum_{a=1}^b v_a c_a .
$$
Retain all the original cut inputs through $p$ in the base. In particular even a late reference directly to an older vertex is accounted for.

**Cost of the base.** Remove all $b$ skipped gates and send each later reference to any of them to $p$. The formerly missing gate now follows its parent $p$. All following gates through $S$ are star, with positive inputs. The gate forming $2P_*$ is increasing since $P_*=2^e(w_*+u_*)>u_*$. It can be the sole missing predecessor in the base chain. All other gates after it remain star. Thus $n_*$ has a one-site construction in $L-b$ additions. At the cut, every original value is strictly less than twice its base value, and this persists under addition. Consequently $n_*\le n<2n_*$. The one-site bound for the base is at most $2^{1-b}B$, where $B=2^{L-\lambda(n)}$.

**Cost of an increment.** Fix $a$ with $c_a>0$. Let $H$ count post-cut gates with a zero projected parent, counting a gate with both zero parents once. Initialize a scalar addition chain with a single 1. Ordinary gates after $r$ have a nondecreasing projected sequence, starting from zero. While the previous projection is zero, the first positive projection can only copy the initial 1. Contract copies and zero gates. At the second missing site the projections satisfy $P'=2^e(w'+u')$ and $S'=P'+u'$. If $P'>0$, then $P'>u'$; both positive inputs at $2P'$ give a strict increase over $S'$. If $P'=0$, all three are zero. Subsequent gates are again star. Thus the projected scalar chain for $c_a$ uses at most one nonstar gate and at most $L-r-H$ additions. Scaling it by $v_a$ and appending it to the star prefix through index $l_a$ gives at most one nonstar gate in total.

During this replay, after $H'$ gates with zero input, each value produced so far is at most $2p\,2^{H'}\max(1,c')$, where $c'$ is its projection. This is true at the cut since every value through $r$ is at most $2p$. A gate with two positive projected inputs preserves the bound by addition. With a zero input the sum of the two maxima is at most twice the maximum of 1 and the projected sum. Hence
$$
 n\le 2p\,2^H c_a
       \le 2^{1+j-l_a+H}v_a c_a .
$$
The second inequality uses chronological growth up to $p$. Applying the one-site theorem to the construction just given yields
$$
 \nu(v_a c_a)\le 2^{l_a+L-r-H-\lambda(v_a c_a)}
                    \le 2^{1+j-r}B=2^{-b}B .
$$
Zero terms can be omitted. Subadditivity now gives $\nu(n)\le(b+2)2^{-b} B$. The factor equals 1 at $b=2$ and decreases thereafter. This proof charges the full set of contributions through a skipped vertex together, even when they feed both $t$ and $w$.

**One skipped entry.** For $b=1$, write $z=p+v$, $c=c_1$. The split remains exact. If $n_*$ stays in the binade of $n$, its cap improves from $B$ to $B/2$, which closes the case. Otherwise $n_*$ is in the preceding binade. In adding $v c$ to $n_*$, at least $\lambda(n)-\lambda(vc)$ binary carries are forced if $vc>0$: reaching the new top bit must propagate a carry through all bits above the leading bit of $vc$. Therefore $\nu(vc)\le\lambda(n)-\lambda(vc)$ is a second sufficient test. One can use $\nu(vc)\le B/2$ and $n\ge zc$ to obtain the simpler sufficient condition $z/v\ge2^{B/2}$. The bare factor $3/2$ at $b=1$ leaves the whole class open.

**Checks.** The [integer replay](suffix_layers.py) verifies the circuit identity, the contracted star or one-site programs, both length and size bounds, and the individual budgets. One test starts by doubling to $p=2048$, then takes $3072=p+1024$, $3328=3072+256$, $4096=p+p$, $7168=4096+3072$, $10496=7168+3328$, $17664=10496+7168$. Take $t=10496,w=17664$, $e=h=1,m=4$, return from $V$ to $X$, and use older indices $1,1,0,3,3$ counted from $V$ for the remaining five star additions. The three pieces are
$$
 149063680=119877632+26675200+2510848 .
$$
The base falls below $2^{27}$. The three caps are $128+64+32=224\le256$. No optimality of this chain is required.

### An all-suffix condition when just one vertex was skipped

Let the three entries be $p,z=p+v,a_r=p+q$, so $v<q\le p$ and $r=j+2$. Assume that a star chain of length $l$ reaches $q$ with $v$ available; the given star prefix through $q$ is always one choice. The following sufficient condition depends only on these prefix data:
$$
                         p+v\le 2^{j+1-l}v .
$$
Here replace **both** $z,a_r$ by $p$, keep the earlier cut inputs, and replay. The base endpoint $N$ has a one-site construction in at most $L-2$ steps, since the two gates disappear. At the cut each original value is at most twice the corresponding base value; hence $n\le 2N$, including equality, and the base costs at most $B/2$.

The complementary projection sets all inputs through $p$ to zero and assigns the two remaining inputs $z,a_r$ the values $v,q$ respectively. Call its endpoint $I$, so $n=N+I$. The initial star chain through $q$ supplies both $v$ and $q$. All later chronological outputs have projection at least $q$ starting at $r$. Contract every zero-parent copy. At the last nonstar step the same inequality $2P'>S'$ holds for positive projections. If $H$ counts zero-parent gates strictly after $r$, then $I$ consequently has a one-site construction in at most $l+L-r-H$ additions.

Set $M=(p+v)/v$. At the cut every positive projected input bounds its original value within a factor $M$, since $(p+q)/q\le M$. The zero inputs have actual value at most $p$. Each later gate with two positive projected parents propagates the current ratio bound by addition. At a zero-parent gate the other input has projection at least $q$ because the gate is chronological after $r$, or is the last nonstar doubling of a positive projection. Thus its allowed actual size is at least $Mq>p$; a factor of two pays for the zero parent. At the endpoint $n\le M2^HI$. Under the sufficient condition this gives $\lambda(n)-\lambda(I)\le j+1-l+H$, and the population of $I$ costs at most $B/2$ as well.

For instance, use the star prefix $1,2,4,8,16,32,64,128,192,224$, with $192=128+64$ and $224=192+32$. Take $v=4,q=16,p=224$, then $z=228,a_r=240$; the difference 12 needed to make 240 directly from 228 is absent. Here $j=9,l=4$, and the new test is $228\le256$. This covers any subsequent allowed prefix and suffix, including arbitrary additional length before $w$. The checker includes 640 continuations, including cases where $t$ is on either side of the first hole. If $q=p$ and one uses the original length $l=j$, the sufficient comparison reduces to $p\le v$, which fails. This is a genuine limitation of this particular uniform estimate.
