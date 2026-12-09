# The remaining two-site chain must cross a narrow binade boundary

Fix the last-site configuration of [the shared-crossing proof](mass-last-site.md). The prefix through $P$ has at most one nonstar step. The next steps are $b=P+u,\ 2P=P+P$ with $P>3u$. The suffix is star and its only references to values before $2P$ are exactly two minor uses of $b$. The proof here needs no other restriction on the prefix. Write $L$ for the length and $k=\lambda(n)$.

Let $F$ be the number of paths from the endpoint to $2P$ and $G$ the number to $b$. Then
$$
n=2PF+(P+u)G,\qquad 0<G\le 2F .
$$
To see the upper bound, track coefficients from $2P$ onwards. The initial pair for $2P$ is $(1,0)$. At an ordinary suffix addition the new ratio $G/F$ lies between the two input ratios, since both denominators are positive. At a reference to $b$ the ratio increases by $1/F_{\rm prev}\le1$. There are exactly two of these references.

Delete the occurrence of $u$ in forming $b$. The two endpoint contributions are
$$
     e=P(2F+G),\qquad D=uG,\qquad n=e+D.
$$
Both branches retain the hypotheses needed for the [edge-contribution bound](edge-contribution.md), without assuming KS for arbitrary smaller integers. In the $e$ construction $b$ becomes a copy of $P$; omit it and form $2P$ chronologically. Every subsequent step still adds a positive value to its predecessor. For $D$, start with the actual prefix through $u$, and follow the coefficients of $b$. The coefficient at $2P$ is zero; the first use of $b$ starts the positive suffix at one. Later coefficients are nondecreasing. Contract all zero-input additions and scale the resulting star coefficient chain by $u$. Each construction therefore has at most the earlier missing site. In particular, if $e\ge2^k$, the general edge length and ratio bounds put both branches at most at $L-k-1$ construction small steps. Their populations sum to at most $2^{L-k}$ by the one-site theorem.

If $e<2^k$, then $D/e\le u/(2P)$, by $G\le 2F$. Thus
$$
   2^k\le n<2^k\left(1+\frac{u}{2P}\right)<\frac76\,2^k .
$$
Moreover $e\ge2^{k-1}$, so its construction in at most $L-1$ steps gives $\nu(e)\le2^{L-k}$. Let $d=\lambda(D)$. In $e+D$ the carry entering column $k$ must propagate from column $d$ or lower, since $D$ has no ones above $d$ and $e<2^k$. There are at least $k-d$ binary carries. Each carry decreases the population of the sum by one relative to $\nu(e)+\nu(D)$. Therefore a possible violation also requires
$$
                \nu(uG)>k-\lambda(uG).
$$
Both tests are necessary for an exception; meeting both does not imply a violation. When $P=2^d U$, successive doublings towards $P$ narrow the allowed part of the binade by a further factor two each.

The [exact control](two_port_check.py) checked 56,730 constructions formed from two specified prefixes with all tested labelled suffixes through six further additions. The same-binade test covered 52,864 and the carry test covered another 2,935. The remaining 931 missed both tests. For example, continue the prefix through $712$ from the [4057 example](census-coupled-echo.md) by $1115=712+403,\ 1518=1115+403,\ 2633=1518+1115,\ 4151=2633+1518$. Here $F=3,\ G=5,\ e=3916,\ D=235,\ k=12$. Both tests miss: $3916<4096$, and $\nu(235)=6>5=12-\lambda(235)$. The endpoint itself has population six and the chain has 17 additions. These counts characterize the chosen control family only.
