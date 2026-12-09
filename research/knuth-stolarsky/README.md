# The Knuth–Stolarsky addition-chain conjecture

**Lean formalization, 9 December 2026.** Every star chain of length $L$ ending at $n$ satisfies $\nu(n)\le 2^{L-\lfloor\log_2 n\rfloor}$. Lean also proves the underlying population bound for every finite ordinary interval graph with nonnegative integral vertex weights. The argument derives the actual layout numerators, discharges the finite verdicts and returns to the endpoint of the given chain. For unrestricted chains the marked-layout cases and physical nonstar rewrites remain open in Lean. [Star-chain theorem](lean/StarInterval.lean) · [Interval-graph theorem](lean/OrdinaryInterval.lean) · [Build instructions and open obligations](lean/README.md)

**Marked interval audit, 8 December 2026.** A single-site interval marked at both ends exposed a lost joint choice in the geometric checker. The corrected branch has mass 13/4. A separate finite calculation recovered all 27 scalar traces, and four direct arguments cover the 20 active marked placements. The note includes both regressions and a first theorem to formalize in Lean. [Audit, code and formalization plan](nonstar/marked-interval-audit.md)

**Arbitrary number of missing predecessors, 8 December 2026.** The [right-to-left induction](nonstar/hole-induction.md) reduces unrestricted Knuth–Stolarsky to the marked interval inequality for arbitrary finite root count. An exchange can change the literal block if it also reduces the number of holes. The two exchanges that keep that number preserve every later protected block. This conditional proof candidate and its computer-assisted graph premise await independent review.

**Three missing predecessors, 8 December 2026.** The [three-site proof](nonstar/three-site-interface.md) gives the construction inequality at arbitrary length for at most three missing predecessors, conditional on the earlier computer-assisted results. A skipped block can be rebuilt even when it contains another missing predecessor. Serial exits and immediate returns then fit the same interval graph. The arbitrary-rank induction above extends this earlier reduction.

**Two-site result, 8 December 2026.** The [shared middle interval proof](nonstar/two-site-interface.md) now gives the construction inequality for every parent-labelled chain with at most two missing predecessors. It uses the project's earlier computer-assisted results, which await independent review. Unrestricted KS remains open.

Research drafts and exact Python checks, 8 December 2026. This work was developed by Neill Clift with OpenAI Codex. It concerns the [Knuth–Stolarsky problem on LeftToSolve](https://lefttosolve.com/p/oeis-a003313). The unrestricted problem is open. The arguments here are available for mathematical review and for formalization in Lean.

For a positive integer $n$, let $\nu(n)$ count its binary ones and let $\lambda(n)=\lfloor\log_2 n\rfloor$. Given a chain of length $L$ ending at $n$, we seek $\nu(n)\le 2^{L-\lambda(n)}$. Taking $L=\ell(n)$ gives the usual conjecture. Keeping $L$ explicit matters: a star chain longer than a shortest chain gives a weaker conclusion.

| Start here | Scope |
| --- | --- |
| [Star-chain paper (PDF)](star/KS-Star-Chains.pdf) · [Proof and replay instructions](star/README.md) | Every star chain satisfies the construction bound. The independent Lean formalization includes the weighted interval-graph theorem, the finite cases and the conversion to the chain endpoint. |
| [One nonstar step](nonstar/one-nonstar-step.md) · [Nonstar manuscript (PDF)](nonstar/Nonstar-chains.pdf) | Conditional on the weighted interval argument and its new 20-placement finite supplement, every parent-labelled chain with at most one missing predecessor satisfies the construction bound. |
| [Two nonstar steps](nonstar/two-site-interface.md) · [Proof checks](nonstar/README.md) | The two-site reduction joins two marked boundaries, including the case in which they designate the same ordinary interval. |

## A place to continue the proof

Fix both parent occurrences at each addition. A nonstar step at $t$ omits $a_{t-1}$. A parent occurrence from index $i$ to $j$ crosses $t$ when $j<t\le i$. Count parallel edges separately. The two-site numerical examples and finite checks refer to live graphs with these parent labels.

1. **Review the final one-site reduction.** The hard case has four crossings and two later uses of the bypassed predecessor. A relaxed partial sum handles a light child whose prerequisite is still unavailable. Reproduce the [finite supplement](nonstar/check_four_relaxed.py) and check the [physical-to-weighted reduction](nonstar/one-nonstar-step.md).
2. **Check the extension to all chain lengths.** The finite calculations use the [propagation lemma](star/proof.md#propagation-from-a-proper-subset) for arbitrarily many heavy positions. The physical induction additionally uses [crossing estimates in a protected suffix](nonstar/rank-cut-audit.md). Either implication can be reviewed independently of the exact light-layout calculations.
3. **Extend the proof to marked intervals.** The ordinary graph theorem and its star-chain consequence are now checked. A light child can become constrained when its prerequisite root enters the prefix. Relate that update to the marked checker and carry the two physical parent occurrences through later rewrites. [Outstanding obligations in Lean](lean/README.md)

The nonstar census is a reproducibility check. At **length nine** the two sufficient tests together covered all 459,567 strictly increasing, live, parent-labelled nonstar graphs in the census. Length here counts all additions. Neither this census nor the replay of the 12509 controls proves the theorem for unrestricted chains.

The [nearby-prefix handoff](nonstar/nearby-prefix.md) describes the earlier reductions and gives an explicit construction at 526538. The [public child-problem notes](https://lefttosolve.com/api/desk/board?problem=oeis-a003313.R1.H2&since=1326500) describe a separate near-maximum-entry result for three or four ones. It controls an absolute threshold at a given index; the two boundary entries in our reduction need only be close to each other.

The [one-addition handoff](nonstar/one-side-growth.md) gives the necessary prefix shape and the example at 16,925,236. All continuations of that example’s prefix are covered. The [prefix census](nonstar/prefix-census.md) covers this normalized case through index 12 with arbitrary suffix length. The later two-site reduction is linked in the table above.

**Paired descent, 8 December 2026.** The [two-input proof and handoff](nonstar/two-live-values.md) now cover every normalized one-addition suffix with at least two doublings between the last hole and the first reuse of the saved value, for arbitrary prefix length. The residual case has one such doubling, a narrow binade range, and a first nonstar step that skips exactly one entry.
