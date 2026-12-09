# Knuth–Stolarsky for a chain with at most one nonstar step

Research proof candidate, 8 December 2026. This is a computer-assisted deduction from the star-chain draft and a new finite check for four crossings. It awaits independent review.

**Claim.** Fix a strictly increasing addition chain from 1 to $n$ with $L$ additions, including a choice of both parents at each step. Suppose at most one addition fails to use the immediately preceding value. Then
$$
                      \nu(n)\le 2^{L-\lfloor\log_2 n\rfloor}.
$$
In particular, the ordinary Knuth–Stolarsky conjecture holds at $n$ if *some shortest chain* for $n$ has such a choice of parents. A counterexample to ordinary KS would therefore require at least two nonstar steps in **every** shortest realization.

## Reduction to two uses of the same value

Remove entries not used in building the endpoint. Every surviving step that used its immediate predecessor retains that predecessor, so this cannot increase the number of nonstar steps. Removing entries only strengthens the length bound. The all-star case is the [weighted interval proof](../star/proof.md).

Let $t$ be the one missing-predecessor site. A jump from step $i$ to an earlier parent $j<i-1$ occupies the integer sites $j+1,\ldots,i$. Count labelled parent occurrences, including two identical older operands separately. At least three jumps cross $t$: its two parent edges and a later reference to the live value $a_{t-1}$. The [one-site reductions](README.md) cover three and all counts at least seven. Separate arguments cover [six](six-crossings.md) and [five](five-crossings.md).

With four crossings, section 5 of the five-crossing proof leaves three consecutive entries $P,b=P+u,2P$. There are precisely two later uses of $b$. From $u$ to $P$ there are doublings, possibly preceded by one star addition $U=u+w$, with $w<u$ already available. Set $U=u$ when that addition is absent. Write $P=2^eU$. Since $P>3u$ and $U<2u$, $e\ge1$.

The [right-side reduction](four-right-normal.md) and the [multiplicity inequality](four-crossing-separation.md) settle zero intervening doublings between the two later uses. The right-side reduction absorbs a possible extra addition immediately after the first use, at no cost in length. The remaining core, in chronological order, is
$$
 P,\quad b=P+u,\quad 2P,\quad\ldots,\quad Z=2^q P,\quad
 T=Z+b,\quad\ldots,\quad X=2^D T,\quad V=X+b .
$$
Here $q\ge1,D\ge1$, and the two dotted portions are doublings. The suffix either starts solely from $V$, or first forms $V+X$ and thereafter can use $V$ and later entries. This distinction is important: preserving only the numerical endpoint $V$ of the core does not justify appending the second kind of suffix.

For $q=1$ the first later use immediately follows $2P$. Its jump from $b$ has weight zero: the step at $2P$ doubles an *older* value and is not a marked chronological doubling. No ordinary jump meets this interval. All left intervals finish at or before $b$. The only possible return on the right starts at the index of $X$, after the first later use because $D\ge1$. The [empty-choice argument](five-crossings.md) therefore gives the endpoint as an ordinary interval polynomial at the original budget. This argument applies to the rewritten chain if the extra addition was absorbed.

## The remaining four-crossing case

Assume $q\ge2$. Write $A,B$ for the weighted interval masses of the left prefix and the right suffix. On the left, omitting the jump that uses $w$ selects $u$ in place of $U$; write its mass as $A_0$. On the right, omitting the jump that uses $X$ selects $V$ in place of $V+X$; write its mass as $B_0$. With no such jump the corresponding mass is unchanged. Each optional jump has an end site private to it in its own interval graph.

Put $c=2^{-q}, x=2^{-e},y=2^{-D}$. Up to a power of two, the endpoint is
$$
                 F=AB+c(A+xA_0)(B+yB_0).
$$
If $h$ is the total number of vertices in the two interval graphs, the required inequality is exactly $\nu(F)\le 2^{h+3-\lambda(F)}$. The [two-boundary derivation](four-boundary-transfer.md) tracks both the endpoint and the length, including the unmarked doubling at the nonstar step.

There are only three extra choices to represent: a root of weight $q$ and two children of weights $e,D$. Either child requires the root. Each child can conflict with one ordinary interval at its own private end site. The children may have smaller weights than the root, so ordering by weight can expose a child first. Insisting on the prerequisite in such an intermediate prefix would invalidate the product bound used by the star verifier.

The [relaxed-prefix proof](four-relaxed-prefix.md) allows those choices until the root becomes available. Its central estimate uses
$$
                         J=(A+xA_0)(B+yB_0).
$$
This is an ordinary interval mass with just two extra vertices. If it reaches the binade of $F$, the star bound on $AB$ and $J$ already settles $F=AB+cJ$. Otherwise $J$ is below the threshold and bounds every relaxed prefix in which the root is unavailable. After the root becomes available, deletion gives the required strict bound on proper prefixes. Every full admissible choice projects to an admissible relaxed prefix, regardless of the order in which the root and children appear. This restores the upper bounds for partial sums while leaving the endpoint calculation exact.

The [supplementary exact checker](check_four_relaxed.py) checks the light-weight cases where the root and a child both occur. The original scalar stage leaves 27 candidate traces; the new exact calculation distinguishes 20 additional placements of the root and children on those traces. The proof uses the finite check only after deriving bounds uniform in all weights, prefix lengths and suffix lengths.

Together these cases exhaust the one-site construction. The argument fixes a single prerequisite with two children. Two missing predecessor sites can impose interacting cover requirements, including one jump that covers both. Their simultaneous treatment remains open.

## Examples and independent checks of the reductions

* A concrete chain exercising **both** optional boundary operands is $1,2,3,4,8,16,32,64,67,128,256,512,579,1158,2316,4632,9264,18528,18595,37123,55718,111436,148559$. Use $4=3+1$, $128=64+64$, $37123=18595+18528$, $55718=37123+18595$, and $148559=111436+37123$. Its normalized mass is $148559/16384$, with $q=3,e=4,D=5$. [Boundary checks](check_four_boundary.py)
* At $n=35186309430255$, both replacing the two uses of $b$ by $P$ and deleting the second use of $b$ drop the endpoint one binade. Both elementary carry-distance estimates fall short. The three-choice proof covers the construction. [Pure-tail proof and arithmetic](four-prerequisite-transfer.md)
* For $m=2^j\ge4$, the earlier four-crossing family based on $u=2^m-1$ attains equality with $\nu(n)=4m$. Thus the exponent in the construction theorem is sharp even with arbitrarily many small steps. [Equality family](five-crossings.md)
* For chains with more missing sites, a separate [least-counterexample lemma](clean-jump-lemma.md) shows that deleting any ordinary jump disjoint from all jumps that cover a missing site must lower the endpoint binade. Its proof does not depend on the star verifier.

## Verification

Running the new checker from this directory with Python 3 and assertions enabled requires only the adjacent star proof's Python source and the standard library.

    python check_four_relaxed.py

The recorded run returned 64 parameter pairs, 392,984 scalar spectra, 27 ordinary exact traces and 20 additional placements, all closed. The [separate inspection of the 20 placements](four-relaxed-traces.md) explains them without repeating the marked graph enumeration. The boundary checker verified 864 parent-labelled endpoint and budget controls. The suffix checker examined 13,132 parent-labelled seven-step suffixes with two uses of the bypassed value. These counts have different meanings; the 20 placements are finite cases of the proof, not a search through 20 example addition chains.