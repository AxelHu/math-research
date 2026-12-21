<!-- 214 analysis -->
# Exact comparison for separated indicator costs and its first transitions

Preprint #214 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Exact checks](../../tools/check_separated_indicators.py) · [Lean](../../formal/SeparatedIndicators.lean)

For any finite number of indicator tests, real $q>1$ and positive mixture weights, write $h_1\ge\cdots\ge h_n>0$ for the reciprocals of the costs, $\Lambda_i=\sum_{j\ge i}\lambda_j h_j$, $u_i=h_{i+1}/h_i$ and $r_i=(\Lambda_{i+1}/\Lambda_i)^{1/q}$. The ordered bound $\sum_i\Lambda_i/h_i$ is the exact optimum if and only if every adjacent pair satisfies

$$
(u_i+r_i)^q\le u_i+r_i^q.
$$

For weights with consecutive ratios at most $M$, the largest dimension-independent upper bound on consecutive height ratios guaranteeing equality is $((1+M)^{1/q}-M^{1/q})^{q/(q-1)}$. This becomes $3-2\sqrt2$ for equal weights at order two.

A weighted decreasing isotonic regression computes the optimum in a full neighborhood across every boundary of that region. Theorem 5 tests its exactness farther away by a finite family of support inequalities on matchings. Two rational counterexamples exhibit incompatible marginals and a missing singleton inequality. A third example demonstrates why the full support test can succeed even if a simple sufficient condition fails.

## Supplements

The [geometric window](README-window.md) locates the first loss of optimality of the fitted suffix model at order two. The [singleton correction](README-capped.md) gives the next transition, an exact criterion for global optimality of the enlarged model and cubic bounds beyond it. The [periodic cubic coefficient](README-cubic.md) · [Coefficient](../../tools/check_cubic_coefficient.py) · [Transition](../../tools/check_cubic_transition.py) · [Endpoints](../../tools/check_cubic_edges.py) identifies the leading term and its exact rescaling near the half phase. The supplements use unit weights. Divide their values by $n$ for equal normalized weights.

## Verification

The Python script uses only standard-library rational arithmetic. It checks the paper's explicit examples, classifies the tight load vectors by exhaustive permutation, and compares the adjacent test with all priority orders for 1872 integer-order models.

~~~sh
python3 -B tools/check_separated_indicators.py
cd papers/separated-indicators
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error paper.tex; done
~~~

## Lean coverage

[Modules](../../formal/SeparatedIndicators/) · [Independent statements](Statement.lean) · [Axiom audit](Audit.lean)

The measurable definitions and the finite priority framework are imported from `ThreeIndicators.HigherBound` in the Proposition 6 supplement to [preprint #210](../three-indicators/). All results below allow real orders greater than one unless a formula is explicitly specialized.

| Part | Lean declarations in `SeparatedIndicators` |
|---|---|
| Upper bound on arbitrary finite measure spaces | `tail_integral`, `ordered_bound` |
| Secant comparison and all consecutive block lengths | `safe_charge`, `strict_after`, `block_le`, `block_strict` |
| Adjacent ratio test and scalar uniform threshold | `criterion`, `cutoff_iff`, `cutoff_lt_one`, `safe_of_cutoff` |
| Fitted vector and its balance certificate | `balance_sum`, `projected_upper`, `projected_value` |
| Change of support under a tied merge and exact two-pool formula | `tied_delta`, `two_pool_loss` |
| Marginal compatibility and explicit simultaneous realization | `adjacent_capacity`, `mixture_sum`, `marginal`, `no_conflict` |
| Measurable upper bound from a finite support mixture | `support_bound` |
| Finite support principle for arbitrary nonnegative matrices, including necessity | `hull_domination`, `active_support`, `expense_derivative`, `controls_iff` |

The finite support principle uses separation of the convex hull of the active gradients from the translated nonnegative orthant. It proves both directions without assuming gradient domination. The application to the indicator problem still uses paper reductions to suffixes, interval partitions and the matching support coordinates. The geometric tail argument for the optimal finite-dimensional threshold, the construction and continuity of the regression, and the full neighborhood theorem are also paper results.

With Lean and mathlib v4.29.0, run from the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build SeparatedIndicators
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/Audit.lean
~~~

## Source files for the extensions

[Geometric window](geometric-window.pdf) · [Source](geometric-window.tex) · [Checks and coverage](README-window.md) · [Exact arithmetic](../../tools/check_geometric_window.py)

[Capped indicators](capped-indicators.pdf) · [Source](capped-indicators.tex) · [Checks and coverage](README-capped.md) · [Exact arithmetic](../../tools/check_capped_indicators.py)

[Periodic coefficient](cubic-coefficient.pdf) · [Source](cubic-coefficient.tex) · [Proof scope and checks](README-cubic.md)

The main library imports all three extensions. The [combined audit](Audit.lean) checks all 49 modules. The supplementary statements and audits can also be run separately.

~~~sh
for f in WindowStatement WindowAudit CapStatement CapAudit CubicStatement; do
    lake env lean -j1 -t0 -DwarningAsError=true "papers/separated-indicators/$f.lean"
done
~~~
