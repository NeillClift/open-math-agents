# A signed-gap path theorem and an optimal nonstar example

8 December 2026. This is a new, computer-assisted extension of the
positive-gap path theorem. All finite steps use Python integers. The two
scripts in this folder, [the certificate](signed_path.py) and
[independent controls](signed_path_controls.py), are its only executable
dependencies.

## Statement

For a positive dyadic number write \(\lambda(x)=\lfloor\log_2x\rfloor\)
and let \(v(x)\) count ones in its terminating binary expansion. A subset
of \([f]=\{1,\ldots,f\}\) is independent if it contains no consecutive
indices. Let \(\mathcal F\) be any nonempty family of independent subsets.
Give each site a nonzero integer grade \(g_i\), write \(a_i=|g_i|\),
\(N=\{i:g_i<0\}\), and \(T=\sum_{i\in N}a_i\). Put

\[
 Y=2^{-T}\sum_{J\in\mathcal F}2^{-\sum_{i\in J}g_i}
 =\sum_{J\in\mathcal F}2^{-\sum_{i\in J\triangle N}a_i}.
\]

**Theorem.** For every \(f\ge1\), \(v(Y)\le2^{f-\lambda(Y)}\).
Every subset may be chosen or omitted independently. There is no upper
bound on the magnitudes of the grades or on their number.

## Proof

Every summand is a power of two at most one. The path independence numbers
are \(I_0=1,I_1=2,I_f=I_{f-1}+I_{f-2}\). Thus \(v(Y)\le I_f\);
this settles \(c=\lambda(Y)<0\). For \(c\ge0\), forming the highest bit
consumes at least \(2^c\) summands, so \(v(Y)\le I_f-2^c+1\). The
largest population possible for an integer in \([0,B]\) is
\(L(B)=\lfloor\log_2(B+1)\rfloor\).

**Two monotonicities for mass.** For a fixed sign choice, increasing a
magnitude decreases or preserves every summand in the second display
formula. For the *full* independent family and fixed magnitudes, turning
any positive sign negative also decreases or preserves total mass. To
see this, include each site independently with probability
\(t_i/(1+t_i)\) if positive and \(1/(1+t_i)\) if negative, where
\(t_i=2^{-a_i}\). The full mass equals \(\prod_i(1+t_i)\) times the
probability of an independent subset. Turning a sign negative increases
one inclusion probability. The event of independence is decreasing
under inclusion. Coupling both choices to the same independent uniform
random numbers proves the assertion. We use sign monotonicity only on
the full family, which always majorizes the subfamily's *mass*. We
bound the subfamily's population separately.

Let \(r\) sites have magnitude at least five and \(k=f-r\). Group the
summands by their exact choices on the \(r\) sites. Each group is a
common dyadic shift times a number whose numerator, after clearing
the denominator \(2^{\sum_{\rm small}a_i}\), is at most
\(\prod_{\rm small}(1+2^{a_i})\le17^k\). Indeed allowing the whole
small cube gives exactly that product whatever the signs. Thus

\[
  v(Y)\le2^rL(17^k),\qquad
  Y\le(3/2)^k(33/32)^r .
\]

For \(f\ge96\) we bound \(Yv(Y)/2^f\). When \(r\le2f/3\), insert the
last two estimates and \(L(17^k)\le5f+1\); the resulting exponential
factor is maximized at \(r=2f/3\). The result is at most
\((5f+1)[(3/4)(33/32)^2]^{f/3}<(5f+1)(4/5)^{f/3}\le1\).
The final inequality follows from \(481\cdot4^{32}<5^{32}\) and
\((486/481)^3(4/5)<1\), bounding the ratio at every succeeding \(f\).
When \(r\ge2f/3\), use \(I_f\le2(13/8)^f\), which follows by induction
from the recurrence. Maximize the mass bound at \(r=2f/3\).
The result is at most \(2[(13/16)^3(3/2)(33/32)^2]^{f/3}<
2(7/8)^{f/3}<1\). As \(2^c\le Y\), both bounds suffice.

For \(1\le f\le95\) use the following exhaustive integer procedure.
Denote by \(H_f\) the mass of the full path with every grade \(+1\).
We have \(H_0=1,H_1=3/2,H_i=H_{i-1}+H_{i-2}/2\). The bases \(i=2,3\)
and the recurrence give \(H_i\le2^{i/2}\) for \(i\ge2\).
For \(i=1\), \(\lambda(H_1)=0\). The two monotonicities bound every
\(c\) by \(\lambda(H_f)\le\lfloor f/2\rfloor\).
For any integer upper bound \(C\) on \(c\) in this range, the raw test
\(I_f<2^C+2^{f-C}\) suffices for every \(0\le c\le C\). The right
side is nonincreasing there. A grouped population upper bound
\(U\le2^{f-C}\) likewise suffices.

1. Loop through \((f,r)\). Bound mass by the smaller of \(H_f\) and
   the full-cube product and apply the raw and grouped tests above.
   For surviving pairs enumerate the multiplicities of magnitudes
   one through four. This sharpens the product bound. Group at each
   cutoff \(j=1,2,3,4\), fixing membership at all \(r_j\) sites heavier
   than \(j\). The bound is \(2^{r_j}L(\prod_{a_i\le j}(1+2^{a_i}))\).
   Retain the minimum of these bounds \(U\). It holds for every
   orientation and every larger value of a heavy grade.
2. For each surviving multiset enumerate all words, denoting each
   large site by five. For each word, the full positive independent
   mass at these clipped magnitudes supplies an upper bound for
   every sign pattern. Apply the raw or grouped test. For an unresolved
   word apply the same tests to every sign mask still needed. If a
   sign mask closes by this mass bound and the sign-independent \(U\),
   all supersets of that mask close by monotonicity of full mass.
3. For remaining sign masks, fix the independent set \(B\) selected
   among the sites of magnitude at least five. Its neighbours are
   unavailable. Big selections and all forced absent small sites
   contribute a common shift, so drop that shift when bounding the
   population of this group. Let \(A\) be the surviving small sites.
   For independent \(J\subseteq A\), set
   \(e(J)=\sum_{i\in J\triangle (N\cap A)}a_i\),
   \(m=\max_J e(J)\) and \(Z=\sum_J2^{-e(J)}\). The normalized group
   for any subfamily becomes an integer in \([0,2^m Z]\) on clearing
   \(2^{-m}\). Thus \(\sum_B L(2^mZ)\) bounds the population. This
   bound applies for *all* actual magnitudes at least five since fixing
   the chosen big set removes their common shift in that group.
   The use of clipped magnitudes to bound the *whole mass* is separate.
   When this last grouped test closes a sign mask, its supersets must
   still be examined because this grouped bound can vary with signs.

The certificate evaluates full masses on a common dyadic denominator
and coefficient exponents by addition and maximization respectively.
At an available vertex retain two states according as the preceding
vertex is absent or present. To include the vertex use only the prior
absent state. To omit it use both. A blocked vertex resets the present
state. Every possible term is thereby counted with multiplicity one. The
certificate reports 4,655 pairs, 19,556 refined multiset tests, 79,041
ordered words, 1,162 tight unsigned words, 34,562 signed mass tests and
9,648 final signed group tests. Every final test passes.

The control program recomputed the masses and final bounds in all 9,648
tight instances by literal subset enumeration, independently of the two
state recurrences. It also tested the stated inequality directly on all
329,500 combinations of a nonempty subfamily and a word from the sign
alphabets \(\{-3,-1,1,3\}^f\) for \(f=1,2,3,4\), and
\(\{-1,1\}^5\). Run both scripts with Python 3.10 or newer without
optimization.

## Consequence for an actual addition chain

Fix a pair of parents for each operation of an increasing addition
chain. Contract unary doubling operations, including an operation
\(2u\) whose chosen parent \(u\) precedes the previous chain entry.
The \(f\) remaining operations, with source \(b_0=1\), have the form
\[
b_i=2^{\alpha_i}b_{p_i}+2^{\beta_i}b_{q_i},\qquad
p_i<i,\quad q_i\le i-2\ (i\ge2),\qquad p_1=q_1=0 .
\]
These index inequalities are hypotheses on an orientation, and either
input may be tried for the designated minor \(q_i\). Set
\(\rho_0=0,\ \rho_i=\alpha_i+\rho_{p_i}\),
\(g_i=\rho_i-\beta_i-\rho_{q_i}\).
Assume all these grades are nonzero. For simplicity take the root to
be \(b_f\), optionally followed by \(\tau\) doublings of the output.
Ignore unused vertices or charge them as extra cost. Write \(D\) for
the number of physical doubling operations among the ancestors ahead
of the optional final \(\tau\) doublings. A reverse path is uniquely
specified by its chosen minor indices, which are nonconsecutive. Each
path operation is a separate choice even when both edges have the same
contracted parent. The normalized recurrence of \(2^{-\rho_i}b_i\)
therefore gives the path family in the theorem and the endpoint equals
\(n=2^{\tau+\rho_f+T}Y\).

It follows that **if \(\rho_f+T\le D\)**, this construction has
\(v(n)\le2^{L-\lambda(n)}\) where \(L=f+D+\tau\), or any larger
length after charging unused work. In particular an optimal
construction of this form establishes the Knuth–Stolarsky bound for
its endpoint. A useful sufficient test for \(\rho_f+T\le D\) is that
\(N\) itself occurs in the path family: that route uses exactly
\(\rho_f+T\) physical doublings and cannot visit a doubling twice.
Disjoint choices of several negative minor branches only help if one
actual path realizes all of them and none of the positives. The
theorem gives a dyadic bound for any orientation, but the construction
hypothesis is needed for this deduction.

**Example with no optimal star chain.** The endpoint 12509 has an
optimal chain of length 17 and shortest star length 18 ([OEIS A349044](https://oeis.org/A349044)).
Use the actual chain

    1 2 4 6 12 13 24 48 96 192 384 768 781 1562 3124 6248 12496 12509.

The base operations are \(6=4+2,\ 13=2\cdot6+1,\
781=13+2^7\cdot6,\ 12509=2^4\cdot781+13\).
The four grades are \((1,3,-6,4)\); the major-anchor exponents are
\((2,3,3,7)\). Thus \(\rho_f+T=7+6=13=D\). The eight route exponents
in the endpoint are \(0,2,3,4,6,7,12,13\). The only negative choice
is realized by taking the major at 12509, the minor at 781, then the
major at 6. The bound applies to a genuine optimal nonstar construction.
More generally \(2^b(12\cdot 2^a+13)+13\) has the same type of
construction for integers \(a,b\ge1\); its grades are
\((1,3,-a,b)\) and \(\rho_f+T=3+a+b=D\). This family has construction
bounds; no assertion of optimality for all \(a,b\) is required.

**Why the physical slack test cannot simply be assumed.** The length-five
chain \(1,2,3,4,7,11\) with \(4=2+2,\ 7=3+4,\ 11=7+4\) contracts to
\(3=2+1,\ 7=3+4,\ 11=7+4\) with \(D=2\). The last two operations
must designate the preceding base as the major to meet the secondary
parent restriction. Taking \(2\) as the first major gives
\(\rho=(1,1,1)\) and \(g=(1,-1,-1)\). The required simultaneous
negative choices 2 and 3 are incompatible, and \(\rho_f+T=3>D\).
Taking 1 as the first major gives \(\rho=(0,0,0)\) and \(g=(-1,-2,-2)\),
which also overcharges. In the better orientation the signed theorem
yields \(v(11)\le8\); the construction needs \(v(11)\le4\), and
\(v(11)=3\). Length five is indeed optimal: every length-three chain
which can reach 11 in its next step must end at least at 6; the only
possibilities are \(1,2,3,6\), \(1,2,4,6\) and \(1,2,4,8\), and none
contains two entries summing to 11. This example shows a physical
normalization obstruction even among optimal fixed chains.
