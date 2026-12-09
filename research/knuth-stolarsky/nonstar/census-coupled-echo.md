# Two four-crossing sites with a shared intermediate addition

8 December 2026. This calculation proves the construction inequality for a particular infinite family of two-nonstar chains, by elementary population estimates. Its two pieces can exchange two distinct values. The calculation also permits multiplication of the endpoint by any scalar having a KS-certified construction.

## Construction

For integers $e,d\ge1,q\ge2$, put $m=e+q+d$ and define

$$
 H=1+2^{-q}(1+2^{-e})(1+2^{-d}),\quad
 H_R=1+2^{-q}(1+2^{-e}),\quad H_L=1+2^{-q}(1+2^{-d}).
$$

Starting from 1, double $e$ times to $P$, make $b=P+1$, then double $P$ a total of $q$ times. Add $b$, double $d$ times to $w$, and add $b$ again to obtain $u$. Thus $u=2^mH$ and $w=2^mH_R$. The first doubling following $b$ bypasses it.

Choose separate triples $(e_1,q_1,d_1),(e_2,q_2,d_2)$. Use the first triple to construct $u,w$. Make the extra star addition $U=u+w$, and double $U$ a total of $e_2$ times to $P'$. Make $b'=P'+u$, double $P'$ a total of $q_2$ times, add $b'$, double $d_2$ times, and add $b'$ again. The final value and length are

$$
 n=2^{m_1+m_2} B,\qquad B=H_1H_2+H_{1R}H_{2L},\qquad
 L=m_1+m_2+7.
$$

Indeed the coefficient of $u$ in the second construction is $2^{m_2}H_2$. The coefficient of $w$ is $2^{m_2}H_{2L}$, because the two uses of the separate operand $u$ contribute nothing to that coefficient. The first doubling after each $b,b'$ is a physical nonstar step.

## A labelled example

Take both triples equal to $(2,2,1)$. The values, with a parent pair for every addition, are

```
1, 2=1+1, 4=2+2, 5=4+1, 8=4+4, 16=8+8, 21=16+5,
42=21+21, 47=42+5, 89=47+42, 178=89+89, 356=178+178,
403=356+47, 712=356+356, 1424=712+712, 1827=1424+403,
3654=1827+1827, 4057=3654+403.
```

Both sites at 8 and 712 have exactly four crossing occurrences. No single occurrence crosses both sites. No index between them provides a single-input cut: with the initial 1 at index zero, the arcs from indices 8 to 3, 9 to 7, 12 to 8 and 13 to 11 cover every cut index from 4 through 12 (cut index $j$ is blocked by an arc with head $>j$ and tail $<j$). Before the second bypass, $u=47, w=42, U=89>3u/2, P'=356>3u$. These are necessary structural tests from the last-site reduction. The example makes no claim to saturate all of its arithmetic caps, or to be a shortest chain. The endpoint identity reads $4057=47^2+42\cdot44$.

## Population bound

Write $\nu$ for the population of the terminating binary expansion, allowing positive dyadics. We prove the stronger inequality

$$
                    \nu(B)\le 2^{7-\lceil\log_2 B\rceil}.
$$

The unexpanded factors satisfy $H_i\le25/16$, $H_{iR},H_{iL}\le11/8$, giving $2<B\le1109/256<8$. The first product has 25 labelled dyadic monomials and the second has nine. Each of the nine reappears, with exactly the same weight, inside the first product: choose the same monomials from its two factors. Merge those nine pairs into nine individual powers of two. There are now 25 terms in total. Thus $B\le4$ gives $\nu(B)\le25\le32$.

For $B>4$, both $q_i$ equal two. If one is at least three, its two factors are at most $41/32,19/16$, so $B\le(41/32)(25/16)+(19/16)(11/8)=1861/512<4$. Set

$$
 (x,z,w,y)=(2^{-e_1},2^{-d_1},2^{-e_2},2^{-d_2}).
$$

With both roots equal to two, the polynomial for $B$ is

$$
 [1+(1+x)(1+z)/4][1+(1+w)(1+y)/4]
 +[1+(1+x)/4][1+(1+y)/4].
$$

Every variable is at most $1/2$, and if smaller than $1/2$ it is at most $1/4$. By positivity, for any named pair constrained to $\le1/4$ the maximum is attained by taking that pair exactly $1/4$ and the other two exactly $1/2$. For pairs $xz,xw,xy,zw,zy,wy$, respectively, substituting gives $1024B$ at most $4073,4057,3973,4145,4057,4073$. Only the pair $zw$ allows $B>4$. Thus either at least three variables equal $1/2$, or $x=y=1/2$.

If three equal $1/2$, write the remaining variable as $t$. For $t=x,y$ we have $128B=495+119t$; for $t=z,w$ we have $128B=517+75t$. Their populations are at most $8+6=14$ or $3+4=7$. If $x=y=1/2$, direct expansion gives $64B=242+33z+33w+9zw$, whose population is at most $5+2+2+2=11$. Every possibility gives $\nu(B)\le16$, proving the claim.

In particular let $a$ have any construction of length $L_a$ satisfying $\nu(a)\le2^{L_a-\lambda(a)}$. Concatenate it with this physical family by taking $a$ as the new initial value. Submultiplicativity of population and $\lambda(aB)\le\lambda(a)+\lceil\log_2 B\rceil$ give $\nu(an)\le 2^{L_a+L-\lambda(an)}$. The same estimate permits appending a certified factor or using several of these families. There is no hypothesis about the optimality of their numerical endpoints.

The [independent integer check](census_coupled_echo.js) generated 15,625 physical chains for $1\le e_i,d_i\le5$, $2\le q_i\le6$. It checked the endpoint formula, length and stronger population bound in every case. Twelve examples had normalized mass above 4.

This proof applies to the specified intervening addition $u+w$ with $w$ equal to the preceding value of the first block. It does not characterize arbitrary two-hole boundary pairs.
