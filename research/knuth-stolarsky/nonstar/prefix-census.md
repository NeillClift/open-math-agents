# Exact finite prefix census with arbitrary suffix length

Consider the normalized one-addition case with a fixed increasing, parent-labelled prefix through $w$ at index $i$, and an earlier $t<w$. Put $u=w+t$ and $U=2w+t$. The two later references use $S=2^eU+u$. Use the right-side notation $h,m,F,Q,g$ of the [two-side calculation](two-side-closure.md). These results have the same one-site, serial and star-chain premises as the two-site reduction.

**Uniform sparse estimate.** Set

$$
 b=\left\lceil\log_2((22U+3u)/16)\right\rceil .
$$

If $3\nu(U)+2\nu(u)\le2^{i+5-b}$, every normalized suffix satisfies the construction bound, independent of its exponents, the permitted return, and the length after the return. Indeed $r=2^{h+m}Q$, $s=2^mQ+F$, $F\le Q$ and $n=2^e U(2r+s)+us$. The star constructions of $Q,F$ give $\nu(Q),\nu(F)\le2^{g-\lambda(Q)}$. With a return $F$ may lose one binade and its construction contracts one gate. Each product $vQ$ or $vF$ has population at most $\nu(v)2^{g-\lambda(Q)}$, by binary expansion of $v$. This costs three copies of $\nu(U)$ and two copies of $\nu(u)$ in these units. Also $\eta=s/(2r)\le3/8$, so

$$
 n/(2^{e+h+m+1}Q)=U(1+\eta)+2^{-e}u\eta\le(22U+3u)/16 .
$$

Since $L=i+e+h+m+6+g$, the displayed test follows.

**Combining the two shifts of $UQ$.** For fixed $h$ the first two shifts of $UQ$ can be counted as one product by $(2^{h+1}+1)U$. The third is a shift of $UF$. The two terms in $u$ are unchanged. Since $\eta\le 3/2^{h+2}$, set

$$
 b_h=\left\lceil\log_2\left(U+(6U+3u)/2^{h+3}\right)\right\rceil.
$$

It suffices that $\nu((2^{h+1}+1)U)+\nu(U)+2\nu(u)\le2^{i+5-b_h}$. After the growth reductions any surviving $h$ satisfies $1\le h\le d=\lceil\log_2(w/t)\rceil$. The checker tests each of those finitely many $h$ with no bound on $m,e,g$.

**The binade of the suffix multiplier.** Let $D=e+h+m+2$, $K=2^{\lambda(n)-D}$, $G=2^{g-\lambda(Q)}$, $\sigma=Q/2^{\lambda(Q)}$, and $K_0=K/2^{\lambda(Q)}$. The [prefix growth conditions](prefix-reduction.md) on any remaining representative include

$$
 UQ>(2-2^{-h})K,\qquad uQ<K,\qquad 2^dtQ<K .
$$

Since $U<2u$, $K\le UQ<2K$, whence $K_0$ is either $2^{\lambda(U)}$ or $2^{1+\lambda(U)}$. For each of these two choices and each $1\le h\le d$, the lower and strictly excluded upper bounds on $\sigma$ are

$$
 \sigma_0=\max(1,(2-2^{-h})K_0/U),\qquad
 \sigma_1=\min(2,K_0/u,K_0/(2^dt)).
$$

Skip $\sigma_0\ge\sigma_1$. A prefix value $v$ available at index $l$ and followed by the star construction of $Q$ gives $\nu(vQ)/G\le2^{l-\lambda(v\sigma)}\le2^{l-\lambda(v\sigma_0)}$. The identical bound applies to $vF$, since $F=Q$ or its one-binade loss is paid for by a saved gate. The prefix through $v$ may have its earlier missing predecessor; the one-site result applies. For the proof at a nonphysical value $v=(2^{h+1}+1)U$ use its actual alternative prefix built by taking $U$, doubling $h+1$ times and adding $U$. One may also use the binary bound $\nu(v)$ for either product in units of $G$. Thus define $c(v,l)=\min(\nu(v),2^{l-\lambda(v\sigma_0)})$. The chronological indices of $t,w$ differ by precisely $d$ in any residual prefix. Set

$$
 p=c(w,i)+c(t,i-d),\quad c_u=\min(c(u,i+1),p),\quad
 c_U=\min(c(U,i+2),p),\quad
 c_H=\min(c((2^{h+1}+1)U,i+h+4),2c_U).
$$

The cost in these units is at most $c_H+c_U+2c_u$ for the same four contributions as the combined-shift test. The construction budget divided by $G$ is $16\cdot2^i/K_0$. Certifying this comparison for every nonempty interval covers every unresolved setting of the suffix parameters.

**What gets enumerated.** The [C++20 checker](prefix_census.cpp) enumerates strictly increasing numeric addition chains from 1, extending a prefix by every distinct sum of two earlier entries that exceeds its maximum. It includes all legal choices of $t$ and even prefixes with unused vertices, extra missing predecessors or a nonancestor $t$. The mathematical implication is for the stated one-addition class. Parent-dependent growth conditions are applied as necessary conditions for a residual representative.

For each pair $(t,w)$ the checker uses the smallest index found for $w$ in any such prefix containing $t$. The scalar conditions and bounded star witnesses only get easier at larger indices. If the uniform test misses, the checker searches for a star chain reaching $w$ while containing $t$ in at most $i$ additions, or one reaching $U$ while containing $u$ in at most $i+2$. Either can replace the corresponding prefix, after which only the last missing predecessor can remain. These searches use exact positive integer addition and double-growth bounds. The tests following the star searches use the necessary prefix growth and the fixed-$h$ estimate above.

The unpruned run through index 11 visited **174,234,975** nonempty prefixes and **62,815** distinct pairs, with zero unresolved. Of the 40,081 pairs first seen at index eleven, the uniform test covers 36,062, the two star searches cover 3,607 and 405, prefix growth rules out six, and the remaining pair $(t,w)=(324,341)$ is covered by combining the two shifts of $UQ$ at $h=1$. Thus this finite prefix census has no suffix-length cutoff.

The accelerated run through **index 12** also leaves zero. At index 12 it visited 206,005,966 numeric prefixes. Of the 110,761 pairs first retained there, the uniform test covers 100,915, the star searches cover 8,639 and 1,173, growth covers 27, and the combined-shift test covers six. The final pair is $(t,w)=(341,648)$, so $h=d=1$, $u=989$ and $U=1637$. At $K_0=1024$ use $\sigma_0=1$; the three caps $c_H,c_U,c_u$ are $11,6,8$, giving $33\le64$. At $K_0=2048$ the lower endpoint is $3072/1637$; the corresponding caps are $11,6,7$, giving $31\le32$. This establishes the one-addition construction bound for every residual prefix with $i\le12$ and every compatible suffix. Independent set enumeration reproduced prefix and first-seen pair counts through index seven.

Build, for example, with `c++ -O3 -std=c++20 prefix_census.cpp -o prefix_census` or `cl /O2 /EHsc /std:c++20 prefix_census.cpp`. Run `prefix_census 11` or `prefix_census 12 --fast`. Use `--witnesses` to print the actual star constructions. With `--fast`, a prefix at index $a$ and endpoint $x$ with $s_0=a-\lambda(x)$ is skipped if $2^{s_0+1}\ge5(N-s_0)+8$, where $N$ is the maximum requested index. Every descendant through index $N$ satisfies the uniform estimate: its $s=i-\lambda(w)$ is at least $s_0$, $\lambda(w)\le N-s_0$, $\nu(U)\le\lambda(w)+2$, $\nu(u)\le\lambda(w)+1$, and $b\le\lambda(w)+4$. The two population bounds follow from $w\le2^{\lambda(w)+1}-1$ and $t<w$. All skipped occurrences are covered directly. Minimum pair indices and prefix counts printed in fast mode refer only to the remaining enumeration.
