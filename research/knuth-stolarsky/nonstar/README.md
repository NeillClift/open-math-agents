# Nonstar addition chains and the Knuth–Stolarsky bound

**Marked interval audit, 8 December 2026.** The [audit and regression examples](marked-interval-audit.md) correct two errors in the geometric checker and give direct arguments for all 20 active light-role placements. A separate integer implementation reproduces the 27 scalar traces. The result concerns the marked graph premise of the induction.

**Arbitrary number of missing predecessors, 8 December 2026.** The [right-to-left induction](hole-induction.md) reduces unrestricted Knuth–Stolarsky to the marked interval inequality for arbitrary finite root count. An exchange can change the literal block if it also reduces the number of holes. The two exchanges that keep that number preserve every later protected block. This conditional proof candidate and its computer-assisted graph premise await independent review.

**Three missing predecessors, 8 December 2026.** The [three-site proof](three-site-interface.md) gives the construction inequality at arbitrary length for at most three missing predecessors, conditional on the earlier computer-assisted results. A skipped block can be rebuilt even when it contains another missing predecessor. Serial exits and immediate returns then fit the same interval graph. The research proof awaits independent review. Four or more sites remain open.

**Two-site result, 8 December 2026.** The [shared middle interval proof](two-site-interface.md) now gives the construction inequality for every parent-labelled chain with at most two missing predecessors. It uses the project's earlier computer-assisted results, which await independent review. Unrestricted KS remains open.

For a strictly increasing addition chain of length $L$ ending at $n$, write $\lambda(n)=\lfloor\log_2 n\rfloor$ and let $\nu(n)$ count its binary ones. This research note studies the construction inequality $\nu(n)\le 2^{L-\lambda(n)}$. When $L$ is the shortest possible length $\ell(n)$, the inequality gives the scalar Knuth–Stolarsky bound for that endpoint. The unrestricted conjecture remains open.

The [updated manuscript](Nonstar-chains.pdf) and its [editable LyX source](Nonstar-chains.lyx) collect the one-site theorem and the reductions for two sites. The [one-site proof candidate](one-nonstar-step.md) depends on the computer-assisted [star-chain interval theorem](../star/README.md). Its extra finite check handles a prerequisite that can enter after its child. The [two-site proof index](two-nonstar-steps.md) distinguishes unrestricted-length deductions, necessary conditions for a least counterexample, and finite controls.

## One missing predecessor

Fix the two parent occurrences at every addition. A site $t$ is **mandatory** when neither chosen parent is its immediate predecessor. Let $k$ count the labelled parent jumps $(j,i]$ containing $t$, including the two jumps from $t$ itself. Two equal parent occurrences count twice. A graph is **live** if every entry is an ancestor of its endpoint. A numerical step can have several parent representations, so the hypotheses must be checked for the representation being used.

| Hypothesis | Conclusion in this proof |
| --- | --- |
| One mandatory site, live graph, $k=3$ | An explicit exchange gives a star chain of the same length and endpoint. It may change intermediate values. |
| One mandatory site, live graph, $k=6$ | Pairing two crossing terms at a time proves the construction bound. |
| One mandatory site, $k\ge7$ | A mass estimate proves the bound at every length. It also applies to several sites when no jump covers two sites and every site has at least seven crossing jumps. |
| One mandatory site, live graph, $k=5$ | The construction bound holds at every length by grouping nested jumps or moving a skipped addition to its only later use. |
| One mandatory site, live graph, $k=4$ | Single use reduces to five crossings or a star chain. With two later uses of $P+u$, the [relaxed-prefix proof](four-relaxed-prefix.md) bounds the resulting two-boundary sum. |

Here the weight of a jump counts the chronological doublings it crosses. Every live one-site graph has $k\ge3$. The [full path argument](path-models.md) gives the definitions, exchange, mandatory-cover test and checkpoint construction. The [six-crossing proof](six-crossings.md) includes further conditions at five crossings. The [calculation for six crossings](six-crossing-review.md) checks each of its mass inequalities.

## Two missing predecessors

A shared crossing closes the case at any length. If there is no shared crossing, consecutive missing steps and single-input serial compositions also satisfy the construction inequality. The unresolved last site must have four crossing occurrences, with two later uses of the bypassed value. The [last-site proof](mass-last-site.md) narrows the remaining interface to two prefix entries $w,u$ separated by just one addition or two with distinct side operands. The [two-site index and checks](two-nonstar-steps.md) give the exact hypotheses and commands. The elementary [two-block proof](census-coupled-echo.md) covers one infinite family with no separating single input.

## Signed gaps

The [mixed-sign proof](zero-gaps/mixed-proof.txt) bounds dyadic sums over any nonempty family of nonconsecutive subsets of the minor-step labels, at arbitrary depth, with arbitrary integer gaps and at most two zero gaps. For its application to a chain, let $\rho$ be the exponent of the all-major path, $S$ the sum of the absolute values of negative gaps, and $D$ the physical doubling budget of the represented chain. The construction bound follows under $\rho+S\le D$. The proof and the [carry bounds used by its verifier](zero-gaps/two-zero-proof.txt) explain why a finite computation covers unbounded gap magnitudes.

The optimal length-ten chain for 141 in the mixed-sign proof realizes both signs and two zeros with $\rho+S=D=5$. An explicit three-zero set family has population nine at budget eight. This obstruction concerns the abstract family of subsets. Whether a physical chain can realize a specified family and gaps is a separate constraint.

## Reproducing the results

From this directory, run the following with Python 3.10 or later and assertions enabled. The commands use the standard library and the bundled input for 12509.

```text
python check_controls.py
python check_exchange.py --depth 9
python check_six.py --depth 9
python check_five.py --depth 9
python check_four_bounds.py --depth 9
python check_controls.py --depth 9 --quick
python zero-gaps/mixed_residual.py
python zero-gaps/check_primitives.py
```

To reproduce the new finite proof supplement, run `python check_four_relaxed.py`. It checks 392,984 scalar spectra, 27 unmarked exact traces and 20 additional marked placements. For serial compositions run `python census_series.py`. To exercise the new two-site physical branch calculations run `python mass_last_site_check.py 9` and `python two_port_check.py`. The [verification table](two-nonstar-steps.md#proof-checks-and-limits) gives the rest, including the independent JavaScript check for the coupled family.

| Check | Expected result |
| --- | --- |
| 12509 | All 28 supplied length-17 numerical chains pass the termwise bound with the recorded parents. |
| Three crossings | A same-length star chain is reconstructed for all 36,063 qualifying length-nine graphs. |
| Five crossings | All 83,443 qualifying length-nine graphs pass. Four longer controls reach the hard binade and exercise both types of exchange and both nested-pair estimates. |
| Four crossings | At length nine, 70,808 single-use graphs rewrite to star or five crossings. The other 8,413 have two uses of the skipped top. The separate checker also tests the equality family and simple tails. |
| Six crossings | All 41,885 qualifying length-nine graphs pass. Of these, 41,275 pass the coarse test, 588 use the initial pair and 22 use equal-weight full links. The final pairing in the all-length proof is covered by its analytic argument. |
| Combined length-nine census | Of 459,567 live parent-labelled nonstar graphs, the mandatory-cover test handles 414,387 and the checkpoint construction handles the remaining 45,180. |
| Mixed signs | With one zero, all 43 residual roots close. With two zeros, all 17,813 residual roots close in 60,674 boxes. |
| Independent arithmetic controls | Direct enumeration agrees with the two verifier routines on 87,296 bounded-coin intervals and 37,448 sign assignments. |

The length-nine census includes nonoptimal chains and distinguishes parent choices. The construction inequality holds for longer chains only under the stated proofs' hypotheses. Additional controls include [the cover calculations](mandatory-cover.txt), [independent signed checks](signed-gaps/signed_path_proof.md), and the optional command `node zero-gaps/physical-control.cjs 10`, which enumerates all increasing parent-pair prefixes through length ten to verify the 141 example and its minimality.

**Nearby-prefix follow-up.** The [boundary analysis](nearby-prefix.md) gives an ancestry exchange and a way to combine two distinct side operands before estimating their population. A failed combined bound forces a run of doublings. The [labelled endpoint 526538](d2-side-sum.md) reaches the previous last-site residual and distinguishes the two estimates. The [two-side proof](two-side-closure.md) closes the entire two-addition case, including the pure-doubling prefix and its first-step exception. The remaining two-site case has one earlier operand in the addition from $w$ to $u$.

**One-addition follow-up.** In the remaining case an ancestral operand must reach the boundary value in the fewest steps allowed by doubling. The [proof, examples and open case](one-side-growth.md) give the possible deviations, a way to bound the three contributions from earlier cuts, and a sufficient test for every continuation of a specified prefix. The [finite census](prefix-census.md) covers all such prefixes through index 12 with no suffix-length limit.

**Paired descent, 8 December 2026.** The [two-input proof and handoff](two-live-values.md) now cover every normalized one-addition suffix with at least two doublings between the last hole and the first reuse of the saved value, for arbitrary prefix length. The residual case has one such doubling, a narrow binade range, and a first nonstar step that skips exactly one entry.
