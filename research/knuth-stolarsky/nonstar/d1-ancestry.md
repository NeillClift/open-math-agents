# Moving a side operand to its only use

**Two-site reduction, 8 December 2026.** Assume the two-site last-step reduction and the serial one-site construction bound. Fix the labelled parents in a live, strictly increasing addition chain. Use its residual notation $w<u<2w$, with $u$ reached from $w$ in $d$ chronological additions of earlier side operands. Only $w$ and $u$ can be used downstream from this short segment. The next addition is $u+w$, followed by the last-hole construction. In particular the earlier nonstar step is at or before $w$. Write “ancestor of $w$” for a vertex reached by following the fixed parents backwards from $w$; numerical expressibility using the same values is a different relation.

**Claim.** The remaining cases may be represented with every side operand an ancestor of $w$. In the two-addition case with distinct side inputs, a single nonancestor already suffices to settle the construction.

To prove this, consider $d=1$, or $d=2$ with distinct side operands, and take the latest side operand $t$ that is not an ancestor of $w$. Its only use is the indicated single occurrence after $w$. Indeed, a possible path out of $t$ must reach $w$ or one of the side operands to enter the remaining live construction. A descendant of $t$ cannot reach $w$. A distinct side operand reached by it would itself be a later nonancestor, contrary to the choice of $t$. Thus it has no use at all in the prefix, and there are no other uses in the suffix.

Delete the gate $t=x+y$ from the prefix. At its unique use, instead of $z+t$, append $z+x$ and then $z+x+y$, using $x$ twice if the operands agree. The total length and every retained original value are preserved. The two inserted additions are star and strictly increasing from the current value $z$. Deleting an unused prefix gate can only remove a missing predecessor or turn a missing step into a star step. The values $w,u$ and every gate following $u$ are unchanged. The number of additions between $w$ and $u$ has increased by one.

Starting with $d=2$ now gives $d=3$, covered by the serial bound. Starting with $d=1$ gives two side operands. Equal inputs combine by a shift. Two distinct inputs with a nonancestor allow one further move and give $d=3$. The only case transmitted to $d=2$ has two distinct ancestors of $w$. This gives the stated reduction without assuming the two sides were originally obtainable in separate subchains. Its direct conclusion for $d=1$ is a reduction, not a general proof of that case.

**Example.** Use the prefix

$$
1,2,4,8,9,10,11,16,25,\qquad
9=8+1,\quad10=9+1,\quad11=10+1,\quad16=8+8,\quad25=16+9.
$$

Let $w=25,\ t=11,\ u=36$. Neither 11 nor 10 reaches 25. Move their additions: the prefix becomes $1,2,4,8,9,16,25$, then append $34=25+9,\ 35=34+1,\ 36=35+1$. Both labelled holes remain when the last-hole suffix is appended, and $d=3$ is covered. For a specific suffix take $61=36+25,\ 122,\ 244,\ 280=244+36,\ 488=244+244,\ 768=488+280,\ 1048=768+280,\ 1816=1048+768,\ 3632,\ 4680=3632+1048,\ 8312=4680+3632$. The older site at 16 and the later one at 488 both have four crossing occurrences in the original chain. The earlier binade-and-carry test on $uG$ misses: $8312=7808+504$, $7808<8192$, and $\nu(504)=6>13-8$. This example illustrates a different sufficient condition. It does not assert that all previous mass tests miss the example.

**Another scalar case.** In $d=1$, let $j,i$ be the indices of $t,w$. If $w=mt$ and a star construction of $m$ fits in $i-j$ additions, replace the segment after $t$ through $w$ by that construction scaled by $t$. The original prefix through $t$ has at most one nonstar step; the entire subsequent block scaled from $t$ has at most the other one. The serial theorem applies. This includes every integer quotient $w/t$ with at most two binary ones: the binary method then costs exactly $\lceil\log_2 m\rceil$ additions, and the growth bound guarantees $i-j$ is at least this large. No physical separator in the original graph is needed.

**Checks.** Run `python d1_boundary.py 8` with assertions enabled. At prefix length eight (through $w$) the checker generates all one-hole labelled prefixes and all live one-side or distinct, increasing-index two-side choices with $u<2w$, appending a fixed suffix. Of 229,771 one-side cases, 64,787 allow the transfer and 10,420 allow a second transfer immediately. Of 808,871 two-side cases, 306,209 allow the transfer to $d=3$. Every tested rewrite reconstructs all retained endpoint values, checks strict increase, length and the count of holes, and verifies the new $d$ and suffix operands. The proof permits either temporal order of distinct side inputs.

The [two-side proof](two-side-closure.md) now covers every case reached with two intervening additions. Thus the one-addition case with a nonancestor side operand also closes.

**One-addition follow-up.** In the remaining case an ancestral operand must reach the boundary value in the fewest steps allowed by doubling. The [proof, examples and open case](one-side-growth.md) give the possible deviations, a way to bound the three contributions from earlier cuts, and a sufficient test for every continuation of a specified prefix. The [finite census](prefix-census.md) covers all such prefixes through index 12 with no suffix-length limit.
