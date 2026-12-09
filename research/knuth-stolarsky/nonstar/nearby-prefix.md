# Two nearby entries at the boundary

This continues the [two-site proof candidate](two-nonstar-steps.md). Keep the hypotheses of the last-site reduction, including fixed parents and liveness. The population conclusions below use the [serial theorem](census-series-proof.md). The [two-side proof](two-side-closure.md) resolves the second case studied here. The one-addition case remains open.

**One intervening addition.** Write $u=w+t$, and write the endpoint as $n=uC+wB$, where $0<B<C$. With $L$ additions in the original construction, $i,j$ the indices of $w,t$ and $T=L-i-2$, the last-site coefficients $C$ and $C+B$ have one-site constructions in $T$ and $T+1$ steps. Set $E=w(C+B)$ and $D=tC$. Then $n=E+D$. The two serial constructions have lengths at most $L-1$ and $L-2-(i-j)$. Since $w\le2^{i-j}t$, we have $E<2^{i-j+1}D$. If $E$ reaches the binade $2^k\le n<2^{k+1}$, both branches take at most half the original population budget. If $E<2^k$, then $E>n/2$, so its branch meets the full budget. The carry into column $k$ in $E+D$ takes at least $k-\lambda(D)$ carries. Thus $\nu(D)\le k-\lambda(D)$ suffices in this case. The [single-use exchange](d1-ancestry.md) separately handles inputs outside the ancestry of $w$, and gives a scalar factor criterion when $t$ divides $w$.

**Two unequal side operands.** Write $a>b$ for those operands and $\delta$ for the number of steps from $a$ to $w$. Building $a+b$ first gives the second half-budget whenever $2^{\delta+1}(a+b)C\ge2^k$. If this comparison fails,

$$
 0\le 2(2^\delta a-w)<a-(2^{\delta+1}-1)b .
$$

Thus $b$ must be small relative to $a$. From the second step after $a$ onward, the prefix must double its immediate predecessor at every step until $w$. The single possible first deviation must use $a$, or the previous nonstar site can be exchanged away. [Proof and explicit hit and miss](d2-side-sum.md)

**Earlier pure-doubling reduction (now superseded).** In the pure-doubling branch $w=2^\delta a$, the residual is

$$
 n=a[2^\delta(C+B)+C]+bC .
$$

Deleting the $b$ contribution gives a serial construction: in the suffix beginning at $a$, build $w$ by doublings, form $w+a$, add $w$, and use the existing last-site core. No prefix value below $a$ is needed there. This saves one addition. The omitted $bC$ is also a serial product. Its length is at most $L-3-(i-h)$, where $h$ is the index of $b$. As $n<3wC\le3\cdot2^{i-h}bC$, it already takes at most half the budget. Thus the pure-doubling case closes if the first term stays in the binade of $n$. If it falls below, the same carry test applies to $bC$, because $bC<n/2$. The remaining question is how to pay for the population of $bC$ when that small term pushes the much larger serial product across the binade and the forced carries alone are insufficient. The local shape with an exceptional first addition from $a$ is a separate case.

**One-addition follow-up.** In the remaining case an ancestral operand must reach the boundary value in the fewest steps allowed by doubling. The [proof, examples and open case](one-side-growth.md) give the possible deviations, a way to bound the three contributions from earlier cuts, and a sufficient test for every continuation of a specified prefix. The [finite census](prefix-census.md) covers all such prefixes through index 12 with no suffix-length limit.
