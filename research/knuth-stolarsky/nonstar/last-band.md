# Two four-crossing sites in the remaining band

The [shared middle interval proof](two-site-interface.md) closes the band under the project's earlier computer-assisted premises. The following independent reductions explain which configurations reach that proof and give several direct arithmetic certificates.

In the normalized case $u=w+t$, with $h=1$ and $3K/2<UQ<8K/5$, the first nonstar step has a stronger necessary form. It must sit in
$$
                      p,\quad p+v,\quad 2p,\qquad p>3v .
$$
Here $p$ doubled its predecessor. Exactly two later additions use $p+v$, and these are the only later accesses to entries before $2p$. In particular a first nonstar step $p+q$ with $q<p$ is covered even when its larger parent skips only one entry. Both nonstar sites must now have exactly four crossing parent occurrences. The deduction uses the earlier one-site construction result with its computer-assisted dependencies. It applies to arbitrarily long parent-labelled constructions.

* [First-cut proof](first-crossings.md). The coefficient of each use is propagated through the second nonstar step. The normalized second doubling makes the projected program a valid increasing chain after copies are contracted. This supplies the single and paired population estimates used in the crossing count.
* [Before the first fork](first-approach.md). At a least failing endpoint in the class with at most two nonstar steps, either all steps from $v$ to $p$ double, or there are consecutive $y,v=y+d$, followed by $v+y$ and doublings to $p$. The proof rebuilds strictly smaller endpoints with at most two nonstar steps.
* [Right-suffix bounds](right-band.md). Grouping coefficients in two different ways forces a top carry dependent on each doubling run separately. This bounds each run in terms of the actual population allowance.
* [A window between the sites](later-window.md). A separate least-counterexample reduction counts the nondoublings in an intervening star block, allowing intervening doublings.

## Removing the last missing predecessor with a stored value

Keep the notation of the [previous reduction](two-live-values.md). The actual values are $U=2w+t,\ P=2^eU,\ S=P+u,\ T=4P+S,\ X=2^mT,\ V=X+S$ with $e,m\ge1$. Put $\Delta=P-3u$. It is positive: at $e=1$ it equals $w-t$, and it increases with $e$. We have
$$
                  X=2^{m+2} S+2^m\Delta.
$$
Suppose a positive entry $a$ already available through $S$ satisfies $2^m\Delta=2^j a$ for an integer $0\le j\le m+2$. Starting at $S$, double $m+2-j$ times, add $a$, and double $j$ times. These $m+3$ star steps reach $X$ exactly. The original segment from $S$ to $X$ also took $m+3$ steps. It is legitimate to discard its intermediate entries: the normalized suffix now takes $V=X+S$, may return once to $X$, and otherwise uses $V$ or later entries. This construction keeps $S,X,V$, so all labelled uses in that suffix are available. Only the first nonstar step remains. The rewrite itself is an identity independent of KS.

For $e=1$ one can look for $w-t$ or a stored dyadic multiple satisfying this test. In particular whenever $w=t+y$ is made with the operand $t$, the entry $y=w-t$ is available. Take $j=m$, giving the simple repair $S,2S,4S,4S+y=T$. This covers every $m$ and both return choices. If $w$ immediately follows its ancestor $t$, that gate necessarily uses $t$; hence **all $e=1$ adjacent-ancestor cases close**. A numerical difference alone is insufficient: the chain must actually supply the operand at the time of the new addition.

The [labelled check](first_approach_check.py) exercises the first-fork calculations and this repair. The structural restrictions and the two run bounds still permit two interacting forks. The [shared-interval argument](two-site-interface.md) treats them together.
