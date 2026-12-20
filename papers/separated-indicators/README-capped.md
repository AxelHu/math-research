# Singleton corrections and the second transition for geometric indicators

[Paper](capped-indicators.pdf) · [TeX](capped-indicators.tex) · [First supplement](geometric-window.pdf) · [Main paper](paper.pdf) · [Exact checks](../../tools/check_capped_indicators.py)

Second supplement to preprint #214 by AxelHu, with Codex.

For geometric heights $h_i=w^{2(i-1)}$ with $w=\sqrt{1+t^2}-t$ and $0.999\le t<1$, the original fitted value $P$ comes from nonnegative edge multipliers. Adding upper bounds to these multipliers computes the true optimum $C$ when all suffixes and all singletons are allowed. For every dimension, $C$ is globally optimal exactly when the extra pairs $\{i,n\}$ satisfy their support inequalities. Theorem 1 gives both the criterion and cubic bounds for the remaining gain.

Write $\delta=1-t=\gamma/n^2$. In the window of the first supplement the transition from $P=C$ to $P<C$ precedes the transition from $C=K$ to $C<K$. If $j$ is the first binding singleton, their distance in $\gamma$ has order $n(\sqrt2-1)^{n-j}$. Theorem 3 includes the change of the leading coefficient at a near tie. Theorem 4 gives a uniform expansion of the actual optimum through the logarithmic correction. At fixed supercritical $\gamma$ the gain $K-P$ has order $n^{-1}$, while $K-C$ has order $n^{-5}$.

## Reproduction

Run at the repository root after installing both supplements.

~~~sh
python3 -B tools/check_capped_indicators.py
cd papers/separated-indicators
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error capped-indicators.tex; done
~~~

The script uses the interval types in `tools/check_geometric_window.py`. It verifies the constant bounds by rational arithmetic, then uses two tridiagonal solves with interval derivatives. At each of seven dimensions from 32 to 128, it certifies the two transitions separately to widths $10^{-36}$, including the complementary signs on the entire interval between them. It claims uniqueness within the checked interval in each dimension.

## Lean

[Entry](../../formal/SeparatedIndicators/CappedIndicators.lean) · [Statements](CapStatement.lean) · [Audit](CapAudit.lean)

The new modules use four earlier modules in `SeparatedIndicators`, named `Window`, `Coins`, `Spread` and `Pattern`. They are registered under a separate entry in the same library. With Lean and mathlib v4.29.0, run at the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build SeparatedIndicators.CappedIndicators
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/CapStatement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/CapAudit.lean
~~~

| Part | Results in `SeparatedIndicators.Obstacle` |
|---|---|
| Variational inequality, exact energy and primal value | `box_minimum`, `gain`, `witness` |
| Adjacent identity and arbitrary longer blocks | `cost_change`, `geometric_weights`, `long_loss` |
| Supports and cubic estimates | `score_average`, `terminal_mean`, `gap_mean`, `lifted_mean`, `raised_price`, `tag_assignment`, `tag_gain` |
| Tridiagonal comparison and inversion | `clipped_le`, `difference_bound`, `row_green`, `inverse`, `two_sources` |
| Local response of two competing labels | `width_stability`, `pin_derivative` |
| Both regimes of the exact discrete obstacle minimum | `action_minimum`, `flat_value`, `complete_minimum` |

The load energy modules index labels from zero and use the outgoing multiplier numbered one higher. The discrete Dirichlet modules use endpoints zero and $n$ as in the paper. The last row includes existence of a minimizer, the universal lower bound and the exhaustive selection of the contact point for every $n$ and every positive mesh parameter and cap.

The membership-pattern reductions, the assembly of the finite theorem, verification of the analytic branch bounds, asymptotic analysis and certified interval program remain outside the Lean proof. The paper determines the unrestricted value within explicit cubic errors and gives an exact criterion for equality with $C$. It leaves the exact gain at general parameters on the strict side open.
