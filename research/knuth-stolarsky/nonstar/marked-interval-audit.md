# Audit of the marked interval argument

8 December 2026. I found two erroneous branch counts in the geometric test program and corrected them. The finite verifier uses conflict sets directly and does not call that program. A separate calculation reproduced all of its surviving scalar inputs and closed all the marked cases. The audit concerns the [abstract marked graph](interface-roots.md). The preceding reduction from an arbitrary parent-labelled addition chain to this graph remains a separate proof obligation.

## A configuration the geometric checker mishandled

Let one ordinary zero $z$ occupy a single integer site. Assign the two ends of $z$ to the two weight-one children of a common weight-two root. The children conflict with $z$ and can be selected together. With the root fixed selected and its activity factored out, selecting $z$ contributes $1$ and omitting $z$ contributes $(1+1/2)^2$. The unshifted branch therefore has mass $13/4$. The root-absent branch has mass $2$, so the true full mass is $2+(13/4)/4=45/16$.

The old geometric checker returned $3$ for the unshifted branch. It placed both freed children at the same coordinate and lost their joint choice, of weight $1/4$. Its branch identity then failed. The graph theorem explicitly allows a site to be stretched. The corrected checker realizes that instruction by mapping every closed integer interval $[l,r]$ to $[2l,2r+1]$ before installing any free children or unary cliques. Original intersections are preserved in both directions. An end at a formerly single site now has its own copy on each side.

A second example has an ordinary zero on a piece named **isolated a** and a root of weight two with two unassigned children of weight one, named $a,b$. The old temporary piece for $a$ accidentally had the same name. The true unshifted branch has mass $2(1+1/2)^2=9/2$ and the checker returned $15/4$. Temporary isolated pieces now receive fresh identities. Both examples are regression tests in the [geometric checker](interface_roots.py).

The first example also identifies a hypothesis in zero smoothing. Testing simpliciality on the ordinary vertices alone would permit removal of $z$. Raising both child weights to two then leaves mass $1+(1/4)(1+1/4)^2=89/64$, whereas $F/2=90/64$. The two children would have to be adjacent for that smoothing argument to apply. The marked proof can omit this step completely. As soon as there is a root there is already a positive vertex. With zero roots the ordinary theorem applies.

## Why clipping a prefix is legitimate

The relevant assertion concerns a least hypothetical counterexample. Put $K_0=2^{\lfloor\log_2 F\rfloor}$. In a relaxed prefix a child is optional without its root until that root becomes available. A root may therefore lower the mass when it is added. For two weight-one children, their weight-two root, and two isolated weight-two ordinary positions, in that order, prefix masses from length two onward are

$$
9/4,\quad 25/16,\quad 125/64,\quad 625/256 .
$$

The final binade starts at $2$. A proper prefix crosses that threshold, drops below it, and subsequently crosses it again. The endpoint has population $5$ against an allowance of $16$.

The cut follows from the proper-prefix lemma in the [marked proof](interface-roots.md). For instance, fix the ordinary selected set. For each missing root let $B$ be the product of $1+2^{-w}$ over its unblocked available children. A freely relaxed pair contributes $B$, a selected root contributes $B$ after extracting the root shift, and a forbidden root contributes $1$. Since $B\le4$, discarding the children of $t-j$ forbidden roots costs at most $4^{t-j}$ for each fixed ordinary choice, even if children of different roots meet the same ordinary vertex. Summing gives the missing-root branch inequality. The $2^t$ true branches each have at most $2^{N-t}/K_0$ bits if the relaxed mass reached $K_0$. Ordinary and child deletions give the corresponding two-branch bounds. Together they place every proper relaxed prefix strictly below threshold in a least counterexample. After dividing by the common zero-anchor factor, write the threshold as $K=2^C$.

The product and final-excess estimates need only one-sided inequalities. A selection projects to a valid relaxed earlier selection. A newly touched, previously independent anchor was free before that position, and cannot be selected with it. For the last pair, keep its common untouched anchors once. For a selected final position, all still-free nonglobally-isolated anchors are unavailable. These observations preserve the original suffix and terminal bounds when a root enters late.

## Closing the active marked cases

A light positive has post-absorption weight from 1 through 7. A prerequisite affects the light prefix only when it contains both a root and at least one of its children. Such a root introduces no fresh anchor and has weight at least two. Each child introduces at most one. Distinct active roots must occupy disjoint sets of **positive positions**, including when their children touch the same ordinary vertex.

The [integer scalar calculation](marked-audit/scalar_audit.py) generates the individual sorted-weight and fresh-anchor traces. It agrees with the original on every one of the $31\cdot27=837$ candidate-rectangle decisions, 64 retained parameter pairs, and all 27 surviving traces from 392,984 possible light spectra. The [role calculation](marked-audit/marked_roles.py) partitions the light indices into any number of disjoint root/child groups. Eight of the 27 traces allow an active role. Together they allow 20 placements of one active root and none with two or more. Other roots, including roots with only heavy children, remain possible in the full graph.

Here a proper prefix is settled by the propagation lemma if its exponent $E=C+\sum w_i+D$ satisfies $6\le E\le 2^{t+1+r-C}$, for $t$ positions touching $D$ distinct anchors and $r$ residual zeros. The following inequalities suffice even without enumerating the marked conflict layouts.

| Placements | Reason for exclusion in a least counterexample |
|---:|---|
| 12 | The complete light prefix meets the propagation condition. The active root has only one light child, so its second child is heavy and this prefix is proper. |
| 4 | The light prefix meets the same condition if any heavy position remains. At a full endpoint, $r=0$, $K=2$, and deleting the root and both children leaves one positive of weight three meeting exactly two anchors. Its normalized mass is $B=1+2^{-5}=33/32$. Let $J$ be the normalized mass with just the root missing and its two children free. Essentiality gives $J<2$, so $F_{\rm norm}=B+2^{-q}J<33/32+1/2<2$. |
| 3 | Before the root, two weight-one positions touch no anchor and $r=0$. The empty choice and the two singleton choices alone give $1+1/2+1/2=K=2$ at a proper prefix. This holds even if the two positions conflict. |
| 1 | Before the root, the first position is a weight-one child touching no anchor. The residual zero graph is a single edge. Its independent sets give three choices, and deleting at most one endpoint leaves at least two. The proper prefix has mass at least $3+2/2=K=4$. |

## Independent exact layouts and limits of the audit

A [second layout calculation](marked-audit/marked_roles_layouts.py) generates its own scalar inputs and sums on an integer lattice. It enumerates simple residual graphs by adjacency, allowing every graph without isolated vertices that satisfies the independent-set cap. This includes the required residual graphs and additional ones. For example, a triangle with three leaves on one triangle vertex has 25 independent sets, below the six-vertex cap of 27. It cannot have the requisite spanning factor of edges and three-vertex paths, since a single component would have to cover all three leaves and their common center. The original residual criterion comes from the isolated-vertex condition on every deletion set. [Amahashi and Kano, *On factors with given components*](https://www.sciencedirect.com/science/article/pii/0012365X82900486)

Across the 27 ordinary and 20 marked assignments the second calculation visited 99,147 prefixes and directly checked the population of 7,681 layouts reaching threshold at the end of the light list. Every other branch closed by prefix essentiality, propagation or the suffix product. In separate [many-root controls](marked-audit/reduction_graphs.py), 2,500 deterministic examples with three to five roots exercised 13,764 missing-root branches, 38,677 relaxed prefix masses and 734 shared zero anchors. These sampled counts test the implementation of the identities. The transfer to arbitrarily many roots uses the branch proof and disjointness of positive positions.

Both finite implementations use the same analytic restrictions on weights and the same sufficient propagation inequality. The audit checked the directions of their bounds under relaxed projection, the final pair's shared anchors and the integral terminal excess. Agreement cannot detect a mathematical error common to these lemmas. The audit does not verify all of the physical-chain crossing and rewrite arguments.

## Formalizing the finite part

The enumeration can be part of a formal proof. For a first Lean theorem, fix the 27 scalar traces as explicit finite data. Quantify over every assignment of disjoint light root and child indices satisfying the weight and fresh-anchor conditions. Prove that each assignment has at most one active root and that each nonempty assignment satisfies one of the four conditions in the table above. The four mass arguments then prove why those conditions close every marked realization of such a trace.

A separate coverage theorem must show that every least violating marked graph would survive each sound exclusion and lead to one of the recorded traces. This uses proper-prefix essentiality even when adding a root lowers the mass, as well as propagation for arbitrarily many heavy positions. Encode the dyadic comparisons by scaling to natural numbers. Python can supply finite data or a tree of split and pruning decisions. A Lean checker must verify that the children of each split cover its full parameter range and that every leaf satisfies its stated inequality. A proof of the checker's soundness then makes the generator dispensable to the formal proof.

This gives separate milestones for the finite classification, the analytic reduction to it, and the physical-chain induction. The research programs run the finite checks in Python. A submitted proof must also establish the unrestricted statement in the site's Lean environment, which excludes `native_decide`. Kernel-checked decision procedures or generated proof terms can handle the finite cases. [LeftToSolve problem and proof rules](https://lefttosolve.com/p/oeis-a003313) · [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) · [Gonthier's formal Four Colour Theorem](https://www.microsoft.com/en-us/research/wp-content/uploads/2012/10/4colproof.pdf)

## Reproducing the audit

Run the following from the directory containing this note, with Python 3.10 or later and assertions enabled. The scalar comparison takes the directory containing the original star verifier as its one argument. In the OneDrive archive use **../star-general-2026-12-08** in place of **../star**.

~~~text
python interface_roots.py
python marked-audit/scalar_audit.py ../star
python marked-audit/marked_roles.py
python marked-audit/marked_roles_layouts.py
python marked-audit/reduction_graphs.py
~~~
