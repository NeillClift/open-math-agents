# Knuth–Stolarsky for star chains and some nonstar chains

Research drafts and exact Python checks, 8 December 2026. This work was developed by Neill Clift with OpenAI Codex. It concerns the [Knuth–Stolarsky problem on LeftToSolve](https://lefttosolve.com/p/oeis-a003313). The unrestricted problem is open. The arguments here are available for mathematical review and for formalization in Lean.

For a positive integer $n$, let $\nu(n)$ count its binary ones and let $\lambda(n)=\lfloor\log_2 n\rfloor$. Given a chain of length $L$ ending at $n$, we seek $\nu(n)\le 2^{L-\lambda(n)}$. Taking $L=\ell(n)$ gives the usual conjecture. Keeping $L$ explicit matters: a star chain longer than a shortest chain gives a weaker conclusion.

| Start here | Scope |
| --- | --- |
| [Star-chain paper (PDF)](star/KS-Star-Chains.pdf) · [Proof and replay instructions](star/README.md) | A computer-assisted proof candidate for every ordinary star chain. The central statement bounds the binary population of the weighted independence polynomial of an interval graph. Two exact arithmetic checkers discharge finite cases after analytic reductions. |
| [Five-crossing proof](nonstar/five-crossings.md) · [Nonstar results and replay instructions](nonstar/README.md) | For a live chain with one nonstar step, the weighted interval theorem implies the construction bound for three or at least five crossing parent arcs. Only a restricted four-crossing case remains. The [earlier paper (PDF)](nonstar/Nonstar-chains.pdf) introduces the path model. |

## A place to continue the proof

Fix the two parent occurrences of each addition. A nonstar step at $t$ uses no occurrence of $a_{t-1}$. A parent edge from index $i$ to $j$ crosses $t$ when $j<t\le i$. Count parallel edges separately. A backward path must select disjoint jumps covering every missing predecessor. This gives an exact path sum even at a nonstar step.

1. **Review the five-crossing proof.** Two nested later jumps can be bounded together. If none is nested, the skipped value has only one later use. Moving its defining addition to that use gives a star chain or a six-crossing chain of the same length. [Proof and examples](nonstar/five-crossings.md)
2. **Attack the remaining four-crossing case.** The chain must contain consecutive values $P,P+u,2P$ with $P>3u$. Both later jumps across the missing predecessor must use $P+u$. Replacing those two operands by $P$ must lower the endpoint binade. The proof gives a family attaining equality and a carry bound for this last case. [Four-crossing reductions](nonstar/five-crossings.md#5-what-remains-with-four-crossings)
3. **Formalize the interval argument.** First show that normalizing a star endpoint by its chronological doublings gives the independence polynomial of the jump intervals. The weighted interval inequality is a separate theorem; its finite checks have not been formalized in Lean. The existing LeftToSolve predicate specifies existence of summands and does not require the supplied enumeration to be strictly increasing. Carry the chosen parents explicitly when counting crossings. If rearranging or removing unused steps, justify any claim about the new graph's number of crossings. [Site’s Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a003313.lean)

The nonstar census is a reproducibility check. At **length nine** the two sufficient tests together covered all 459,567 strictly increasing, live, parent-labelled nonstar graphs in the census. Length here counts all additions. Neither this census nor the replay of the 12509 controls proves the theorem for unrestricted chains.
