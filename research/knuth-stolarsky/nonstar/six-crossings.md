# One nonstar site with six crossing parent arcs

The [five-crossing proof](five-crossings.md) builds on the six-crossing theorem below and supersedes the open five-crossing cases discussed at the end.

This is conditional on the weighted interval theorem for activities
`2^-w`, including repeated intervals and all nonnegative integer weights.
Let the notation be as in mandatory-cover.txt. The one mandatory site
is t, and exactly six parent occurrences cross it. Two start at t when
the chain is read backward. Four start later. The allowed budget is
`2^(f-lambda(B))`, where B=n/2^d, f=L-d, and d counts chronological
doublings. H is the interval graph on the remaining jumps, with
`|H|=f+1-6`, and `A=P(H)`.

Put `g=lambda(A)`, `a=A/2^g`, `U=2^(|H|-g)`. Thus 1<=a<2.
All six branch masses are at most A, so lambda(B)-g<=3.
If the difference is at most two the ordinary six separate interval
bounds cost at most 6U, while the budget is at least 8U.
The only case to consider is therefore

    B/2^g >= 8,        allowed binary population = 4U.

## Pair the two arcs leaving t

Write p for the major parent index of t, and m=t-1-p>=1. Each of
the m bypassed steps is a star addition since there is only one
nonstar site, and is a nondoubling since a_p<=a_i<a_t<=2a_p throughout
the block. Deleting those steps and adjoining a_t after a_p produces
a star prefix. All of H splits into a prefix H_L up to and including
t-1 and a suffix H_R on jumps whose lower endpoint is at least t.
There are no H edges between sides. The sum M of the two unscaled
branch masses is exactly A times a_t/a_{t-1} since the shortened
prefix produces a_t instead of a_{t-1} and the suffix is common.
In particular A < M < 2A.

If the new step a_t doubles a_p let alpha=1, otherwise alpha=0. The
new interval graph (shortened prefix times H_R) has |H|-m+1-alpha
intervals and polynomial mass M/2^alpha. Its popcount cap is u0 U,
where

    u0 = 2^(1-m+g-lambda(M)) <= 1.

This result does not require that the bypassed values be unused in the
full chain. Only the two branches now being grouped have been selected.

## The four later crossing arcs

For each such arc i let w_i be its original weight, H_i its link in H,
P_i=P(H_i), and c_i=|H|-|H_i|. Its mass in units of 2^g and certified
population in units of U are

    y_i = 2^(-w_i) P_i / 2^g,        u_i = 2^(-c_i+g-lambda(P_i)).

Deleting c vertices decreases P by at most a factor 2^c; therefore every
u_i is a power of two at most one. A link with c_i=0 is full. For a
proper link with u_i=1, P_i/2^g < 2^(1-c_i) <= 1. Each y_i<2.

Assume these bounds have not already settled the chain. Then
u0+sum u_i >4, so at most one of these five powers of two is <1.
Two full links with the same weight can be combined into a single binary
shift of A, saving U and certifying the chain. Thus the q full links may
be assumed to have distinct weights. Their total y_i is bounded by
a sigma(q), where sigma(q)=sum_{j=0}^{q-1}2^-j, including sigma(0)=0.

Suppose M/2^g<2. Every proper full-cost link contributes <1, and at
most one proper reduced-cost link contributes <2. Thus

    B/2^g < 2 + 2 sigma(q) + (4-q) + [there is a reduced proper link].

For q=0,1,2,3 the right sides are at most 7,8,8,7.5, respectively.
For q=4 the final indicator is zero and the right side is 5.75. This
contradicts B/2^g>=8. Hence M/2^g>=2, u0<=1/2, and all four later
links have u_i=1. There is a full link, since otherwise the four later
masses are each <1, and M/2^g<2a<4.

## Which earlier vertices can be referenced?

A full link must land on a_{t-1}. Any lower endpoint j<t-1 misses
at least the left interval of the nondoubling that constructed a_{t-1}.
More strongly, consider any later crossing whose lower endpoint j is
in [p,t-2]. Suppose it misses ell>=1 left intervals and b right
intervals. The left-link mass before j relative to that before t-1
is exactly a_j/a_{t-1}, since there is no chronological doubling
between these indices. Deleting b right intervals retains at least
2^-b of the right mass. Consequently

    P_i >= 2^-b A a_j/a_{t-1} >= M/2^(b+1) >= 2^(g-b).

This gives u_i <= 2^-ell <= 1/2, a contradiction. Thus all later
references to the bypassed block must land on a_{t-1}, and every
remaining crossing lands strictly before p.

If only one later reference lands on a_{t-1}, move the bypassed block
to that single use. For p<i<t write a_i=a_{i-1}+v_i. Then v_i<a_p
follows from a_i<a_t<=2a_p, so every side operand is in the retained
prefix. Delete the m bypassed steps, which now have no other exterior
uses. At the unique later reference a_r=a_{r-1}+a_{t-1}, start with
a_{r-1} and successively add a_p and the m side operands. This
replaces one step by m+1, preserves strict growth, and makes all steps
star, including the step producing a_t. Its length is unchanged.

## Pair two arcs with the same lower endpoint

Let r=2,3,4 be the number of later references landing on a_{t-1}.
Their earliest reference has a full link. Indeed one of them is full,
their left links are identical, and the surviving sets of right
intervals (those starting at or beyond the reference) shrink as the
reference occurs later. Write w for the weight of this earliest
reference. Each other such reference i has weight w_i>=w, since all
their lower endpoints coincide.

The combined mass of the earliest top reference and any one later
top reference i is

    2^-w [ A + 2^-(w_i-w) P_i ].

The bracket is the interval polynomial of H with one additional
interval (t,i] of weight w_i-w. That new interval misses all left
intervals and intersects exactly the right intervals starting before i.
If the bracket is >=2^(g+1), the pair costs at most U by the weighted
interval theorem; the other two later terms and the initial group cost
at most 3U. Otherwise each other top reference i satisfies

    y_i < 2^-w(2-a).

The earliest top reference contributes a 2^-w. The other 4-r
crossings have proper full-cost links and contribute <1 each. Thus

    B/2^g < 2a + 2^-w[a + (r-1)(2-a)] + 4-r.

For r=2 the right side is <=2a+4<8. For r=3 it is <=a+5<7; for
r=4 it is <=6. All contradict B/2^g>=8. This completes the six-crossing
case. With the three-crossing exchange and the k>=7 estimate, only
k=4 and k=5 remain for one live nonstar site.

## Finite check and an observation at k=5

The exact-rational decision checker `check_six.py --depth 9` passed
all 41,885 live fixed-parent graphs with one mandatory site and six
crossings. In 41,275 cases the binade difference was at most two,
588 more passed after pairing the two arcs leaving t, and 22 more
passed by pairing full links of equal weight. At this depth the final
earliest-top-reference pairing was not exercised.

For k=5 the same pairing at t, followed by three separate bounds, costs
at most 4U and proves all cases with binade difference <=2. In the
remaining binade B/2^g >= 8. All five individual normalized crossing
masses are <2, so at most one can be <=1. At least four arcs have
weight zero and link mass strictly above 2^g. Since the three later
masses total <6, also M/2^g>2, so u0<=1/2. The population budget
here is 2U. Consequently if all three later links are proper and
have normalized mass >1, each costs at most U/2 and the case closes.

Two full links of weight zero among the later crossings also suffice.
Write b=a_{t-1}. Pair one such link with the paired initial mass M:
retain the star prefix ending at b, then append b+a_p and b+a_p+a_q,
where a_t=a_p+a_q. With H_R appended as a disjoint factor this
represents M+A at the cost of two extra interval vertices; there is no
added chronological doubling since a_p<b. The other two later masses
are each <2 on the normalized scale, so (M+A)/2^g>4 and this model
costs at most U. Pair the other zero-weight full link with the remaining
crossing arc: adding that interval to H gives exactly their sum and
adds one interval vertex. Since (M+A)/2^g<3a<6, the last pair has
normalized mass >2 and also costs at most U.

With one full weight-zero link, the first pairing still applies. The
other two proper links close if they both have normalized mass >1, or
if they are induced by nested crossing intervals. In the nested case
begin with the larger link and add the crossing interval that obtained
the smaller link; give it weight equal to the difference of the two
arc weights. This difference is nonnegative, and its link within the
larger link is precisely the smaller link. Binary shifting factors out
the lesser weight. The two terms have normalized mass >2 and the new
interval model uses at most |H|+1 vertices, sufficient for cost <=U.

In particular, whenever all three later masses exceed 1 on the normalized
scale, the case closes: all are zero-weight and the arguments above
apply with zero, one, or at least two full later links. Thus any remaining
case has exactly one of the five normalized masses <=1, and that arc
is later. Both arcs from t itself must have weight zero and normalized
mass >1. For either parent j this mass is a a_j/a_{t-1}, since the
common right factor cancels; hence even the minor parent exceeds
a_{t-1}/a > a_{t-1}/2, with no chronological doubling from that parent
through t. In particular a chronological doubling on either of t's
own two backward arcs suffices to close this five-crossing case.
