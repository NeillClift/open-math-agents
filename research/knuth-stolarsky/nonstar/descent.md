# Closing every normalized one-addition suffix with at least two doublings before its first injection

**Claim.** In the normalized, live, parent-labelled one-addition case $u=w+t$ of the [two-site argument](one-side-growth.md), the construction inequality holds whenever $h\ge2$. Here $h$ counts the doublings of $2P$ before the saved value $P+u$ is first added back. Both the prefix and the rest of the suffix may have arbitrary length. The proof uses the existing star, one-missing-predecessor and serial construction results with their stated computer-assisted dependencies. The argument below uses no finite enumeration.

Let $i$ be the original index of $w$, $g$ the terminal suffix length and $K=2^{\lambda(n)-(e+h+m+2)}$. Put $Y=2^{i+g}/K$. The [earlier reduction](prefix-reduction.md) gives a budget $2^{L-\lambda(n)}=16Y$ and, in any still unresolved chain,

$$
 UQ>(2-2^{-h})K,\qquad U=2w+t,\quad u=w+t .
$$

The endpoint is a sum of three shifted products of $U$ and two of $u$, each multiplied by $Q$ or $F$. A prefix value $p$ at index $l$, followed by a star construction of a positive integer $a$ in $c$ steps, supplies the bound

$$
  \nu(apQ),\ \nu(apF)\le 2^{l+c+g-\lambda(apQ)} .
$$

Indeed the original prefix has at most one missing predecessor. Append the scaled star factors to that prefix. If $F<Q$, then $Q\le2F$ and the factor $F$ saves at least one gate. This pays for a possible one-binade decrease. Each product estimate may use a separate construction.

### Remembering two inputs at the cut

Start with the pair $(x,y)=(w,t)$. Let $j$ be the current index of $x$, let $d=j-\operatorname{index}(y)$, and put $s=i-j$. Retain **both** rows

$$
             U=Ax+By,\qquad u=Cx+Ey.
$$

Initially $(A,B;C,E)=(2,1;1,1)$. At every later cut the gates from $x$ through the original pair are explicit star blocks taking consecutive outputs from one input pair. No other earlier operand is needed by these gates. Each block on inputs $(z,v)$ builds $y=z+v$, then $y+z$, then doubles $d-1$ times to $x=2^{d-1}(y+z)$. The two older outputs are $(x,y)$. Distances in different blocks may differ. The induction maintains $d\ge h$. This holds at the initial cut by the previous growth argument.

The column ratios and construction costs used at every cut are

$$
  1/2\le B/A\le2/3,\qquad A/2\le C\le A,\qquad B/2\le E\le B .
$$

The lengths of available star constructions for $A,B,C,E$ are at most $s+1,s,s,s-1$, respectively, after at least one block has been removed. To see this, set the current inputs independently to $(1,0)$ or $(0,1)$ and follow the $s$ block gates and the last two gates forming $u,U$. For $(1,0)$, the first gate of the innermost block has value 1 and is omitted, the next makes 2, and all following steps increase using their immediate predecessor. For $(0,1)$ both first gates produce 1; omit both. Later steps increase and use the predecessor. The gate for $u$ occurs one step before that for $U$. At the initial cut $A,B,C$ have the same cost bounds; $E=B=1$ is handled identically to $B$. Thus a cap on an $A$ product applies to the corresponding $C$ product, and likewise for $B,E$. A one-binade drop is offset by the saved gate, or the factors agree in the initial exception.

### Following the two values backward

Since $y<x$ and $B/A\le2/3$, the high mass gives $AxQ>(7/4)K/(1+2/3)>K$. Thus each product using $Ax$ or $Cx$ costs at most $2Y$. If $2^d ByQ\ge K$, the construction through the earlier $y$ bounds each $By$ or $Ey$ product by $Y$. The sum of the five product caps is then at most $15Y$. Otherwise,

$$
  2^d ByQ<K,\qquad
  \frac{x}{2^dy}>(2-2^{-h}-2^{-d})\frac BA
             \ge 1-2^{-h-1}-2^{-d-1}\ge3/4 .
$$

The strict inequality at the left matters when $h=d=2$. Any nondoubling after the first step on the way from $y$ to $x$ has two-step growth at most 3, forcing $x/(2^dy)\le3/4$. All of those steps therefore double.

If the first gate doubles too, $x=2^dy$ and the subsequent block is built entirely from $y$. The cut at $y$ is serial and the existing serial result applies. If the first gate omits $y$, it is the earlier missing predecessor. Write this gate as $p+a$ with $p\ge a$, $p<y<p+a\le2p$. The star block from $p$ to $y$ consists of additions of operands at most $p$, because its total increment is less than $p$. None of its entries beyond $p$ has a remaining use except $y$ in the first $x+y$ after $x$: the intervening gates using $p+a$ double, and the outer blocks use only their two designated outputs. Move the block to that use by adding $p$ to $x$ and then adding the old increments to reach $x+y$. Deleting the old block makes $p+a$ a star step. Both $x$ and $x+y$ remain available, so only the final missing site remains. In the remaining case the first step is $y+z$ with $z<y$ a previous operand, and

$$
             x=2^{d-1}(y+z).
$$

Put $J=2^{d-1}A+B$, so that $U=Jy+2^{d-1}Az$. From the bounds on $UQ$ and $2^dByQ$,

$$
  2^{d-1}AzQ >
       (2-2^{-h}-A/(2B)-2^{-d})K\ge K/2.                  \tag{1}
$$

Let $b$ be the distance from $z$ to $y$. The index of $z$ is $j-d-b$. From (1), every product of $Az$ or $Cz$ by $Q,F$ costs at most $2^{1-b}Y\le Y$. The other coefficient for $u$ is $J_u=2^{d-1}C+E$, with $J/2\le J_u\le J$. To build $J$, start with $1$, double $d-1$ times to obtain the inputs $2^{d-1},1$ for $(x,y)$, then replay the $s$ outer gates and the two original gates through $U$. This costs at most $s+d+1$; stop one gate earlier for $J_u$. If $JyQ\ge K$, every $Jy$ or $J_u y$ product costs at most $2Y$. Together with $z$ this again costs at most $15Y$. Hence $JyQ<K$. Together with $UQ>(2-2^{-h})K$, this yields the stronger closeness condition

$$
  \frac zy>(1-2^{-h})\frac{J}{2^{d-1}A}
      =(1-2^{-h})\left(1+\frac{B}{2^{d-1}A}\right)>1-2^{-h}.
                                                               \tag{2}
$$

### Either the cut closes or its index decreases

In particular $y<2z$. Every entry strictly between $z$ and $y$ must feed $y$: after $y$ the only older input is $z$ at $y+z$. No gate through $y$ can have two parents greater than $z$. Following the unique greater parent backwards therefore visits all of those entries. If a gate in this interval omits its predecessor it must be the first one, immediately after $z$. The [single-spine exchange](prefix-reduction.md) applies here verbatim: it replaces this portion by star steps of the same or smaller total length while retaining $y$ and $y+z$. The later steps use solely these outputs. For completeness, let the first omitted-predecessor gate be $c=p+a>z$, $p<z$, $a\le p$. The preceding star block up to $z$ from $p$ has increments below $p$. Since $y-c<z<2p$, the spine to $y$ uses at most one operand from this block strictly beyond $p$. If none, move the block to the use at $y+z$, as above. If there is one, say $z_r$, keep the block through $z_r$, add $p$, then $a$, and then the other spine increments, to reach $y$. Add $z_r$ and the unused block increments to reach $y+z$. The resulting affected gates are star. This closes the case with the one-site result.

Otherwise $y=z+v_1+\cdots+v_b$ along a star spine; each $v_a$ is earlier than $z$, since the total increment is less than $z$. From (1), $2^d AzQ>K$ and, since $B\ge A/2$, $2^d BzQ>K/2$. By the construction costs above, the products of *any* of $A,B,C,E$ with $z$ and either $Q$ or $F$ each cost at most $2^{1-b}Y$. For example the numerator exponent of the cap for $AzQ$ is $j-d-b+s+1+g$, while $\lambda(AzQ)\ge\lambda(K)-d$. For $B$ the numerator drops by one and its product can drop only one binade. The same caps hold for each $v_a$, as $z\le2^{\operatorname{index}(z)-\operatorname{index}(v_a)}v_a$.

Expand

$$
 U=2^{d-1}A(2z+\textstyle\sum v_a)+B(z+\textstyle\sum v_a),
$$

and use the identical expansion with $C,E$ for $u$. Each of the five $U,u$ contributions costs at most $2(b+1)2^{1-b}Y$. If $b\ge2$ the total is at most $15Y$. Hence $b=1$ and $y=z+v$ with $z,y$ consecutive. Equation (2) gives $v/z<1/(2^h-1)$. If $d'$ is the distance from $v$ to $z$, then $z\le2^{d'}v$ forces $d'\ge h$.

Now replace $(x,y)$ by $(z,v)$. Both are actual prefix entries and all later uses across the cut are accounted for by them. The new rows are

$$
 (A',B')=(2^d A+B,\,2^{d-1}A+B),\qquad
 (C',E')=(2^d C+E,\,2^{d-1}C+E).
$$

The componentwise ratio bounds persist by positivity; moreover $B'/A'=1/2+B/(2A')\le2/3$ since $B\le A$ and $d\ge1$. The new $s$ is $s+d+1$. The necessary high mass and the original budget are unchanged, and $d'\ge h$. The index of the upper input has decreased from $j$ to $j-d-1$. There can be no infinite strictly descending sequence of such indices, so every normalized $h\ge2$ construction closes.

### A second entry into the same descent when $h=1$

Even when $h=1$, **every normalized case with $UQ\ge7K/4$ closes**. In this corollary one only requires $d\ge1$. When $d\ge2$ run the preceding proof with the lower mass $7/4$ in place of $2-2^{-h}$. The strict upper bound $2^dByQ<K$ still gives $x/(2^dy)>3/4$ and the strict bound (1), including at equality $UQ=7K/4$. The strict bound $JyQ<K$ yields $z/y>3/4$. Thus a long block closes or gives a new cut of distance at least two.

If $d=1$, then $x$ immediately follows $y$. An actual doubling gives the serial case. If the gate omits $y$, write $x=p+a$ with $p<y<x\le2p$. As in the unique-use exchange above, move the star block from $p$ to $y$ to the single use of $y$ at $x+y$. This removes the earlier missing predecessor. Otherwise $x=y+z$, where $z<y$. Keep the new pair $(y,z)$ and account for the single gate by

$$
    (A',B')=(A+B,A),\qquad (C',E')=(C+E,C).
$$

The upper index drops by one and $s$ increases by one. We have $B'/A'=1/(1+B/A)\in[3/5,2/3]$. Both the new single-gate block and a long block discard the smaller input immediately after adding it to the larger one. Hence, at every cut (also for a string of single gates), the smaller input has no downstream use except in this first addition. To verify the scalar lengths with mixed blocks, project the innermost single gate first. On $(1,0)$ it is a copy and gives the next pair $(1,1)$, whose entries add to 2. On $(0,1)$ it is a copy and gives the pair $(1,0)$; the next gate is another copy. Such a next gate always exists, since the original boundary ends in the two gates for $u,U$. From there all inputs are positive after at most the contracted copies, and later gates are star as before. These contractions again give the bounds $s+1,s,s,s-1$ for $A,B,C,E$. No bound on the number of consecutive single gates is needed. Thus every step decreases the index or settles the construction, proving the corollary.

The suffix formula gives a sharper numerical exclusion for $h=1$. In this case

$$
 n=2^{e+m}(5UQ)+2^e UF+2^m uQ+uF .
$$

Since $uQ>UQ/2>3K/4$, the index $i+1$ of $u$ gives population at most $4Y$ for each of $uQ,uF$. The product $UF$ costs at most $4Y$ as well. If $UQ\ge8K/5$, append the three star additions for $5$ to the prefix through $U$, then append the construction of $Q$. The product $5UQ\ge8K$ has population at most $2^{i+2+3+g-\lambda(8K)}=4Y$. The four terms exhaust the allowance of $16Y$. Any remaining normalized case therefore has $h=1$ and $3K/2<UQ<8K/5$. In this window the uniform ratio in the first growth inequality can be below $3/4$, and the lower bound (1) can be below $K/2$.

If the terminal suffix returns to its previous value, $F<Q$ and its construction saves one gate. Within this last window, $UF\ge K$ then closes the case too. The respective caps for $(5U)Q,UF,uQ,uF$ are $8Y,2Y,4Y,2Y$: use $5UQ>4K$ for the first term, $uQ>3K/4$ for the third, and $uF>UF/2\ge K/2$ for the last. In particular, $F/Q\ge2/3$ would suffice at a return because $UQ>3K/2$. A remaining return necessarily satisfies $UF<K$.

The [exact replay](descent_check.py) reconstructs both column chains on 781 lists of blocks, including mixtures of single gates and long blocks. It tests the five shifted contributions on labelled constructions and exercises all three outcomes of the boundary comparison with rational arithmetic. These are controls for the derivation.
