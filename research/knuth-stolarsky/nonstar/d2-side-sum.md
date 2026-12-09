# The two unequal side operands

This is a deduction for the two-site construction problem. It uses the serial theorem for products of two physical one-site constructions. Fix the remaining configuration in the last-site notes. In chronological order,

$$
   w,\quad w+t_1,\quad u=w+t_1+t_2,\quad U=u+w,\quad
   \ldots,\quad P=2^eU,\quad P+u,\quad 2P .
$$

The two operands $t_1,t_2$ occur strictly before $w$, are unequal, and sum to less than $w$. The later suffix is star and has precisely two further references to $P+u$ as its only uses of entries before $2P$. Let $r,s$ be the endpoint path multiplicities of $2P,P+u$, respectively. Put $B=2^e(2r+s)$, $C=B+s$, $a=\max(t_1,t_2)$, $b=\min(t_1,t_2)$, $z=a+b$. Write $i,j,h$ for the indices of $w,a,b$, in that order. Thus $\delta=i-j\ge1$. Let $L$ be the construction length and $K=2^{\lambda(n)}$.

**Side-sum test.** If $2^{\delta+1}zC\ge K$, then $\nu(n)\le2^{L-\lambda(n)}$.

Indeed

$$
                 n=w(C+B)+zC .
$$

Let $T=L-i-3$. As in the last-site argument, $C$ has a one-site construction of length $T$ starting from one: double to $2^e$, save $2^e+1$, double $2^e$, and attach the physical suffix with its two references to the saved value. The multiplier $C+B$ is the same construction with one further initial doubling. Thus $w(C+B)$ is a serial construction in $i+T+1=L-2$ steps. Since $z<w$, $w(C+B)>n/2$, and its population takes at most half of the original budget.

Construct $z$ by stopping the prefix at $a$ and adding $b$ in one star step. Then attach the construction for $C$. This serial construction for $zC$ has length at most $j+1+T=L-\delta-2$. The displayed test gives $\lambda(zC)\ge\lambda(n)-\delta-1$. This branch also takes at most half, proving the assertion. The original prefix through $a$ may contain its one missing predecessor. No optimality or assumption about the order of the two original side uses is needed.

**Shape forced by failure.** If the test misses, then

$$
    (2^{\delta+1}-1)(a+b)<(1+B/C)w<2w .
$$

This follows by comparing $K\le n$ with $2^{\delta+1}zC<K$. Thus the integer doubling deficit satisfies

$$
    0\le 2(2^\delta a-w)<a-(2^{\delta+1}-1)b.
$$

In particular $a>(2^{\delta+1}-1)b$ and $j-h\ge\delta+1$, since chronological growth is at most a doubling per step. Every step from index $j+2$ through $i$ must be the chronological doubling. In fact any other step at $p\ge j+2$ has value at most $a_{p-1}+a_{p-2}\le3a_{p-2}$. It therefore gives $w\le3\cdot2^{\delta-2}a$, contradicting the strict deficit bound. The statement is vacuous for $\delta=1$.

The step at $j+1$ may initially be the earlier missing site. In this case its larger parent exceeds $a/2$, since the result exceeds $a$. Its bypassed block consists entirely of values greater than $a/2$, so it does not contain $b<a/3$. The pure doublings through $w$ and all later operations use exactly one member of that bypassed block, namely $a$ at its single side use on the path from $w$ to $u$. This receiving step is star. The unique-exit exchange therefore removes the earlier missing site at the same length. After this case is settled, either $w=2^\delta a$, or $w=2^{\delta-1}(a+y)$ for an earlier $y<a$ satisfying

$$
     2^\delta(a-y)<a-(2^{\delta+1}-1)b .
$$

One additional easy closure in the pure-doubling case is $a=2^g b$. Starting at $b$, form $a$ in $g\le j-h$ doublings, then $w$, and continue with the original additions, which use no other older value. This is a serial composition with at most one missing site per factor.

**Control at 32850.** Use the prefix $1,2,3,4,5,8,13,26,52,104$ with $4=3+1,\ 5=4+1,\ 8=4+4,\ 13=8+5$. Use side operands 13 and 1, giving $u=118$, $U=222$, $P=888$, $P+u=1006$ and $2P=1776$. Continue with $2782,3788,6570,9352,13140,19710,32850$, whose added operands are respectively $1006,1006,2782,2782,3788,6570,13140$. Here $r=10,s=15,B=140,C=155,\delta=3$. The two summands are 30680 and 2170. Since $16\cdot2170\ge32768$, both meet their half budgets. Treating the side operands separately misses: $13C=2015$ is below 2048, whereas their sum is above it. The preceding $us$ deletion gives $32850-1770=31080$ and the carry test misses since $\nu(1770)=7>15-\lambda(1770)=5$. The newer reasoning establishes the bound for the entire indicated class without a length cutoff.

The file d2_side_sum.py checks 10,876,652 parameter rows using four labelled prefixes and suffix parent choices through seven additions after $2P$. The combined side construction meets the budget on 10,526,617 rows. Of 107,781 rows missed by both the previous three-term cap and the $us$ deletion/carry test, the new cap covers 62,878. These are counts of generated rows, with repetitions of scalar endpoints and coefficients. They are not estimates of the frequency in an optimal-chain search. The same checks also exercise failures, e.g. $n=16689,\ w=104,\ a=26,\ b=1,\ e=1,\ r=12,\ s=9$. This demonstrates the limit of the grouping inequality. Other exchanges or actual population counts can still close an individual row.

**A control that reaches the last-site residual.** The 26-addition construction below gives $n=526538$ and an original budget of 128:

    1, 2, 3, 4, 5, 8, 13, 26, 52, 104, 109, 122, 226, 452, 904, 1808,
    1930, 3616, 7232, 14464, 16394, 32788, 65576, 131152, 262304, 524608, 526538.

Use $4=3+1,\ 5=4+1,\ 8=4+4,\ 13=8+5,\ 109=104+5,\ 122=109+13,\ 226=122+104,\ 1930=1808+122,\ 3616=1808+1808,\ 16394=14464+1930,\ 526538=524608+1930$, with the indicated intervening doublings (and $3=2+1$). There are four crossing parent occurrences at each missing site. Neither has a unique exit, no occurrence crosses both sites, and the prefix has no single-input cut between the sites. The physical last-site checker enters its residual separate case. Here $w=104,\ a=13,\ b=5,\ e=3,\ r=128,\ s=33,\ B=2312,\ C=2345$. The older separate caps are $64+64+32=160$. Also $n-us=522512<524288$, and $\nu(us)=\nu(4026)=9>19-11$. The side sum gives $526538=484328+42210$, taking $64+64=128$. This example compares the specified certificates; it makes no claim of optimality.

The [two-side proof](two-side-closure.md) covers the cases that remain when the grouped estimate misses.
