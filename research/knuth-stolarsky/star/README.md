# The Knuth–Stolarsky bound for star addition chains

On 9 December 2026 the Lean formalization established that every star chain of length $L$ ending at $n$ satisfies

$$
\nu(n) \le 2^{L-\lfloor\log_2 n\rfloor},
$$

where $\nu(n)$ counts binary ones. The exponent counts the small steps of the displayed chain. When $n$ has a shortest ordinary addition chain that is a star chain, one may take $L=\ell(n)$. The unrestricted ordinary-chain conjecture remains open.

## Read the proof

The proof in Lean constructs the actual interval graph, proves the weighted inequality by induction on its vertex count, and connects every ordinary checker verdict to the graph's mass. [Star-chain theorem](../lean/StarInterval.lean) · [Weighted interval theorem](../lean/OrdinaryInterval.lean) · [Reproduction instructions](../lean/README.md)

The [manuscript (PDF)](KS-Star-Chains.pdf) derives the star-chain result from a stronger inequality for weighted interval graphs. Section 5 controls arbitrarily large weights and Appendix A reduces the residual graph size and binary magnitude range to 64 pairs. Section 6 explains the finite enumeration. The [editable LyX source](KS-Star-Chains.lyx) includes the primary verifier in a folded note.

The [companion proof](proof.md) sets out the reductions alongside the primary verifier. The [notes for the second verifier](residual-core-proof.txt) describe its different tail cutoff, endpoint calculations and residual-graph checks. Both implementations rely on the same mathematical reductions. The draft and the reproduced finite checks are available for independent review.

## Run the finite checks

From the directory containing this README, run the following with Python 3.10 or newer and assertions enabled. Both scripts use the standard library, take no arguments and require no data files.

```sh
python check_interval.py
python residual_core_certificate.py
```

If the interpreter is installed as `python3`, use that name in both commands. Omit the `-O` and `-OO` switches and leave `PYTHONOPTIMIZE` unset.

| Verifier | Expected result |
| --- | --- |
| [Primary](check_interval.py) | 64 candidate pairs, 392,984 sorted light spectra, 27 traces requiring exact layouts, and zero surviving endpoints or tails. |
| [Independent implementation](residual_core_certificate.py) | Nine rows of endpoint counts, ending with `All residual-core cases passed.` |

Each verifier exits with status 0 on success. Both commands passed on Python 3.12.14 on 8 December 2026.
