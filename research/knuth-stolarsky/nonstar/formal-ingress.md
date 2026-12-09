# The two live inputs of a four-crossing fork

This note records the physical exchange used in the Lean proof. A gate has a *missing predecessor* if neither of its two specified operands is the preceding chain entry. Assume the parent-labelled chain is strictly increasing and live, and is a counterexample of minimum length and then minimum number of missing predecessors.

At the reduced cut write the consecutive entries as P, P+v, 2P. Exactly two later reads use P+v, and together with the two reads of P these account for every parent occurrence crossing the cut. The four-crossing mass and population estimates give P>3v and, when v is at index j and P at k,

$$4P>3\,2^{k-j}v.$$

Any failure to double after the first step from v gives a two-step growth factor of at most three. All other steps increase the value by at most a factor of two. Consequently all the steps from the entry U immediately after v through P double. If the gate making U omitted v, its skipped block could be read later only at P+v. Expanding that block at its one use eliminates the missing predecessor. Thus U=v+w for an operand w≤v. The strict growth inequality gives v<2w.

## Where the earlier missing predecessors can lie

For w<v, every intermediate entry strictly between w and v must be used by the time v has been made. The only older input at U is w, and the four-crossing condition and the intervening doublings ensure all gates after U use labels at or beyond v. Each gate at or before v can read at most one operand larger than w, since v<2w. Working backwards, the entry immediately before v must be that operand at v. Repeating this argument shows that every step from the entry immediately after w up to v uses its predecessor.

It remains to exclude a missing predecessor at the very first entry c after w. Write c=p+a with p its larger parent. A missing predecessor gives p<w<c≤2p. Each step strictly between c and v now adds a side operand of value at most w to its current entry.

* If every side operand is at most p, the block after p through w has only the one later use at U. Move the block to this use by the one-use exchange.
* Otherwise take z to be the **largest** side operand added after c through v. Then p<z≤w. Keep the complete original prefix through z. Starting with z, add p and a, then all the original side operands apart from one occurrence of z. Each operand was available by z. The resulting entry is exactly v. To obtain U=v+w, expand w backwards until its summands are entries at or before z. At each expansion at most one parent can exceed z, since w<2p<2z. The number of summands is at most the index difference from z to w plus one.

For the count, write r, j, x for the respective indices of w, v, z. There were j-r-1 side additions after c to reach v. Rebuilding v after z uses two additions for p and a and j-r-2 side additions. Rebuilding U then uses at most r-x+1 additions. The total prefix length through U is at most

$$x+2+(j-r-2)+(r-x+1)=j+1.$$

Every new addition uses the preceding entry. The prefix through z ends by w, so the old missing predecessor making c has been removed. Both v and U survive, and every later parent is available when replaying the original suffix. This contradicts one of the two minima. The argument allows repeated side operands and allows the prefix through z to contain arbitrary earlier missing predecessors.

For the ensuing normalized block, when w<v use the adjacent input labels U and v. Every earlier missing-predecessor gate lies strictly before w, so both parents used at U are at or beyond the required boundary. When w=v, choose v for both input labels and include the doubling U=2v in the initial run to P. These conclusions hold for an interior cut with an already protected suffix under the hypotheses of `PhysicalInlet.Access`.

The Lean statements are [the four-crossing prefix bound](../lean/PhysicalInlet.lean), [the ingress exchange](../lean/PhysicalIngress.lean), and [the two input labels](../lean/PhysicalPorts.lean).
