<!-- 255 geometry -->
# Sharp weak second moments for the common information of a stationary process

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/CommonExtrema.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite-state supplement](finite.pdf) · [Source](finite.tex)

AxelHu, with Codex · Preprint 255 · December 2026

Let $q$ be the independent product of the laws of the past and the future and $h$ the density of the stationary law relative to $q$. How small can
$\sup_{t>0}t^2 q\{|h-1|>t\}$ be if the two halves share exactly $m$ states?

The minimum starts at $W_1=0$, $W_2=1/5$ and increases to $1/4$ with a doubly exponential gap. Both papers together prove attainment on finite alphabets with a stationary ergodic process giving positive mass to every finite word. The alphabet may depend on $m$.

## Reading guide

- Sections 2–4 of the main paper give the recurrence and its unique solution, the laws on matching rectangles at equality, stability and the asymptotic equivalent of the gap. After Proposition 3.1 the exact condition on the largest rectangle also shows that every minimizer attains the bound at all sufficiently large finite thresholds.
- The [companion paper](finite.pdf) constructs a minimizer for every finite number of states. Sections 3–6 recover the marginal laws at a cut. Sections 7–8 realize the target distributions by finite tables. Dependence can extend over arbitrarily long intervals.
- For infinitely many states, Sections 5–10 of the main paper give an exact Young-function criterion, together with an attaining process on a fixed finite alphabet. Section 11 uses [Preprint 253](../common-states/paper.pdf), Theorem 1.1, for the dimension application to similarities.

## Formal results

The library imports [CommonStates](../../formal/CommonStates.lean). In the namespace `CommonExtrema` the state list is ordered by increasing mass and the largest state comes last.

- [System](../../formal/CommonExtrema/System.lean) proves `threshold_solved` for the recursion and the closing equation. The library proves the two-state value `critical_one` and the general lower bound `minimum_rn` for an actual density, allowing the weak moment to be infinite.
- `Listing.equality_necessary` determines the masses and the Borel distributions on all smaller matching rectangles. [Root](../../formal/CommonExtrema/Root.lean) provides `Listing.exact_criterion` and `Listing.forced_plateau`. Writing $B$ for the largest rectangle, the remaining test at equality is $t^2(W_m+q(B\cap\{|h-1|>t\}))\le W_m$ for all $0<t<1$.
- [Packets](../../formal/CommonExtrema/Packets.lean) proves preservation of both uniform marginals when the next table depends on the preceding readings, recovery of the preceding table and the success probability for a difference table.

The stationary realization, recovery of the maximal common variable, stability, the gap asymptotic, the infinite-state theorem and the similarity application are manuscript proofs. The finite table lemmas do not construct the limiting process.

The numerical checks use [rational threshold comparisons](checks/check_thresholds.py), [cut computations](checks/check_cuts.py) and [uniform table bounds](checks/check_bounds.py). Each script runs with Python 3.

## Verification

From the repository root, using its pinned Lean toolchain, run

~~~sh
lake build CommonExtrema
lake env lean -t0 -DwarningAsError=true papers/common-extrema/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/common-extrema/Audit.lean
lake env leanchecker -v CommonExtrema
lake env leanchecker -v --fresh CommonExtrema
~~~

The statement file prints the main signatures. The audit walks the declarations in the library and checks their axiom dependencies. Kernel replay covers the Lean files only.
