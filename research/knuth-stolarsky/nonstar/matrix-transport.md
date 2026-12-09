# Decomposing the two boundary values together

Fix the normalized one-addition suffix of the [growth argument](one-side-growth.md). Its two inputs are the earlier value $t$ and the value $w>t$ at index $i$. There are $J=L-i$ additions after $w$, including those forming $u=w+t$ and $U=2w+t$. For fixed suffix parent choices the endpoint is the positive linear form

$$
 N(w,t)=wG+tC,\qquad B=2^e(2r+s),\quad C=B+s,\quad G=2B+s.
$$

Here $e\ge1$ and $s/(2r)\le3/8$, in the notation of that argument. Thus $B/s\ge22/3$ and $47/25\le G/C<2$. These inequalities are independent of prefix and suffix length.

**Moving a common factor.** Suppose $(w,t)=b(p,q)$, with $p>q\ge1$. Suppose a particular prefix containing $q$ and ending at $p$ in $j$ additions satisfies the construction bound for every normalized suffix, including arbitrary terminal star continuations. For example, the [finite prefix census](prefix-census.md) supplies this hypothesis for the compatible one-addition prefixes through index 12. If $b$ has a star construction of length $k$ and $j+k\le i$, the original construction is covered. Build the smaller prefix and replay the suffix on $p,q$, reaching $N(p,q)$. Now append the star construction of $b$, scaled by $N(p,q)$. This is an allowed continuation after the final boundary, even when the original suffix has already used its permitted return. It ends at the original $N(w,t)$ in $j+J+k\le L$ steps. The proof applies the bound to the new chain at its true endpoint binade. The factor $b$ need not have occurred in the given chain.

**Several pairs.** More generally, suppose there is a positive decomposition

$$
 (w,t)=\sum_{j=1}^m b_j(p_j,q_j),\qquad b_j\ge1,\quad p_j>q_j\ge1 .
$$

For each $j$ take a compatible prefix through $(p_j,q_j)$ of length $a_j$, certified for every allowed continuation, and a star construction of $b_j$ of length $k_j$. Set

$$
 E_j=\left\lceil\log_2\max_{\theta\in\{47/25,2\}}
           \frac{w\theta+t}{b_j(p_j\theta+q_j)}\right\rceil .
$$

Then the following suffices for every suffix:

$$
                       \sum_j 2^{a_j+k_j+E_j-i}\le1 .
$$

Indeed $n_j=b_j N(p_j,q_j)$ has a certified chain of length $a_j+J+k_j$. The identity $n=\sum_j n_j$ uses the same $G,C$ in every summand. The ratio in the definition of $E_j$ is monotone or constant as a function of $\theta$, since the derivative has the sign of $wq_j-tp_j$. Therefore $\lambda(n)-\lambda(n_j)\le E_j$. Divide each bound for $\nu(n_j)$ by $2^{L-\lambda(n)}$, sum, and use population subadditivity. Different summands can use different auxiliary chains.

There is a simpler version for a **least ordinary counterexample** with $m\ge2$. Each $n_j$ is positive and strictly smaller than $n$. Leastness then bounds it using the length of *any* explicit construction. The prefixes producing $p_j,q_j$ and the chains used to multiply by $b_j$ may each have arbitrarily many nonstar steps. The last gate count is still $a_j+J+k_j$. The original chain must be shortest when invoking this exclusion. The only suffix requirement is that its actual two-input transfer has the stated form. This argument on proper subtargets is independent of the computer-assisted premises.

## A coprime family beyond the prefix census

Begin with any star prefix of $a$ additions ending at $x>1$. Append, in order,

$$
 x+1,\ 2x,\ 3x+1,\ 5x+1,\ 10x+2,\ 20x+4,\ 40x+8,\
 t=40x+9,\ w=80x+17 .
$$

For $5x+1$ use $3x+1$ and $2x$. The penultimate step uses $40x+8$ and $1$; the last uses $t$ and $40x+8$. Here $i=a+9$, $w=2t-1$, and the pair is coprime. The following *two* pairs explain the saving:

$$
                    (w,t)=40x(2,1)+(17,9).
$$

For $n_1=40xN(2,1)$ start with $1,2$ as primitive prefix. A star construction of $40x$ costs $a+6$ additions: build $x$, scale the star chain $1,2,4,5,10,20,40$ by $x$, and concatenate. Append this factor after reaching $N(2,1)$. The resulting length is $L-2$, and $n_1>n/2$ since $40x(2G+C)>17G+9C$. For $n_2=N(17,9)$ use the prefix $1,2,4,8,9,17$. This takes $L-a-4$ additions including the suffix. Since $x\le2^a$,

$$
 \frac{n}{n_2}
 =1+40x\frac{2G+C}{17G+9C}
 \le 1+\frac{200x}{43}<8x\le 2^{a+3}.
$$

Each auxiliary chain has only the one missing predecessor in its suffix, so the one-site research result gives each summand at most half the population allowance. For a least offending target the same reasoning works with **any** prefix through $x$, by the proper-subtarget argument above.

As a comparison take $x=2^f$, $f\ge8$, reached in $a=f$ doublings. Then $U=200x+43$ and $u=120x+26$. The [earlier sparse test](prefix-census.md) costs $35$ against $32$. Even the combined-shift estimate at $h=1$ costs $33$ against $32$. At $f=8$, $(w,t)=(20\,497,10\,249)$ has $i=17$; the previous mantissa calculation also returns $33$ against $32$ in its upper binade. The joint decomposition above covers both binades and all $h,e,m$ and terminal continuations. These comparisons concern specific tests. No optimality is asserted for the example chain.

The [exact checker](matrix_transport_check.py) verifies the labelled family, both virtual constructions, the comparisons and a common-factor example where carrying changes the product binade. A pair decomposition with the stated total cost has not been proved for every prefix.
