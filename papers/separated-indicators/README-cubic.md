# The periodic cubic correction for geometric indicator costs

[Paper](cubic-coefficient.pdf) · [TeX](cubic-coefficient.tex) · [Second supplement](capped-indicators.pdf) · [First supplement](geometric-window.pdf) · [Main paper](paper.pdf) · [Exact checks](../../tools/check_cubic_coefficient.py)

Third supplement to preprint #214 by AxelHu, with Codex.

For geometric heights $x_i^2=w^{2(i-1)}$ at order two, let $K$ be the unrestricted indicator optimum and $C$ its restriction to suffixes and singletons. The [second supplement](README-capped.md) gave two-sided cubic bounds on their difference. This paper identifies the coefficient. We use unit weights. Divide both values by $n$ for equal weights $1/n$.

Write $\delta=1-t$, $w=\sqrt{1+t^2}-t$, $u=\delta/((w+t)\sqrt{1-w^2})$, $a=\sqrt 2-1$ and $M=\sqrt{2/(1-a^2)}$. Here $P$ denotes the phase $Ma^J/u\in(a,1]$, where $J$ is an integer. The fitted optimum of the earlier supplements plays no role in the formula. Theorem 1 gives

$$
\frac{K-C}{nu^3}=\frac{1-2d_0/T}{M^2}V(P)+o(1)
$$

as $\delta\downarrow0$ and $n\sqrt{\delta}\to T\in(2d_0,\infty]$, where $d_0^2=\sqrt 2(1-\sqrt{1-a^2})$. It also gives the corresponding per-label limit. This result leaves the critical window $T=2d_0$ and the exact finite value of $K-C$ at general parameters open.

## Reading the proof

- Section 2 replaces random subsets by nested ones with the same inclusion probabilities. For a fixed matching the continuum of thresholds then reduces to a list of prefix comparisons. Theorem 2 proves strict unimodality and gives the full range $[a/2,((4+a)/6)^3]$ of $V$.
- Section 3 specifies the inputs from the second supplement and extracts source labels for which all required distant shifts are valid. Sections 4 and 5 prove the opposite bounds. The lower bound modifies singleton masses. The upper bound changes the joint matching law while preserving each edge marginal, then adjusts the low loads to pay for arbitrary patterns.
- Section 6 gives an exact rescaling near $P=(1+s)/2$ away from the short intervals where a price is within $O(s^2)$ of $s$. Inside them, one scalar maximization determines the coefficient. The preceding label must be treated separately. The gain is of order $s^4$ at the centre, and of order $s^6$ at the two zeros of the leading positive part. Each exact transition endpoint has different one-sided second derivatives.
- For $W(x)=x^3V(1/x)$ the exact rescaling on the indicated branches is $W(2-a^k y)=2(1-a^k y)/(1-a^2)+a^{3k}W(y)$. There are positive-dimensional Cantor sets arbitrarily close to $2$ where the optimal cubic approximation error on a ball of radius $R$ is comparable to $R^3$. On each such set the slope image under $W'$ has half its Hausdorff dimension.

## Reproduction

Run at the repository root with Python 3.10 or later and a LaTeX installation with pdfLaTeX.

~~~sh
python3 -B tools/check_cubic_coefficient.py
python3 -I -B -O tools/check_cubic_transition.py
python3 -I -B -O tools/check_cubic_edges.py
cd papers/separated-indicators
for i in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error cubic-coefficient.tex; done
~~~

The standard-library checker verifies six supplied certificates at phases between $0.51$ and $0.70$. It uses rational arithmetic, bounds $\sqrt 2$ by integer squaring, and checks a common reduction of the candidate inclusion probabilities by both dynamic programming and enumeration of the 610 matchings on 12 sites. Weighted threshold inequalities bound the optimum from above. The geometric tail allowance converts the bounds to the infinite problem. Each verified interval has width at most $6\cdot10^{-10}$ before outward decimal rounding. The script certifies those individual values of $V$, independently of how the candidates were generated. The arguments for the limiting formula and strict unimodality apply to all phases and use no numerical optimizer.

[Transition checks](../../tools/check_cubic_transition.py) compare independent upper and lower bounds for the infinite optimization with enclosures for the scalar maximum in 27 cases. [Endpoint checks](../../tools/check_cubic_edges.py) use the same interval arithmetic to isolate six roots and derivative jumps. These are checks at specified points. The asymptotic estimates are proved in the paper.

## Lean scope

[Statements](CubicStatement.lean) · [Library](../../formal/SeparatedIndicators.lean) · [Audit](Audit.lean)

With Lean and mathlib v4.29.0 and the complete #214 library installed, run at the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build SeparatedIndicators
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/CubicStatement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/Audit.lean
~~~

The following six modules work in the namespace `SeparatedIndicators.Cubic`.

| Modules | Statements | Scope |
|---|---|---|
| [Hinge](../../formal/SeparatedIndicators/Hinge.lean) | `all_thresholds` | Equivalence of all thresholds and all prefixes for finite decreasing prices with nonnegative masses of total at most one. |
| [CallsDual](../../formal/SeparatedIndicators/CallsDual.lean) | `weak_dual`, `draw_cost`, `lift_cost`, `tag_slack`, `prefix_repair` | Finite weak duality, the export bound, the exact cost of the load adjustment, and scalar corrections for slack and fractional reduction. |
| [PhaseStep](../../formal/SeparatedIndicators/PhaseStep.lean) and [PhaseRise](../../formal/SeparatedIndicators/PhaseRise.lean) | `step_bounds`, `floor_price`, `rise` | The feasible head shift and the strict comparison after including the change in squared phase. |
| [PhaseModel](../../formal/SeparatedIndicators/PhaseModel.lean) | `move`, `model_rise` | Strict increase for an abstract family of prefix constraints on $1/2\le P<Q\le1/\sqrt2$, given the model bounds, attainment at both phases and a lower bound at the starting phase. |
| [PhaseTransition](../../formal/SeparatedIndicators/PhaseTransition.lean) | `reduction`, `realizing_prefixes`, `optimal_gain`, `reciprocal`, `cylinder_error`, `cylinder_gaps`, `first_slope_gap` | The finite upper estimate and attaining prefix tests under explicit inequalities, optimization of the limiting quadratic, reciprocal transformation and finite iteration of the error and gap identities. |

The paper identifies the concrete prefix data and proves the hypotheses of the abstract model. Nested rearrangement, compactness, existence of approximate dual certificates, the two assignments on the original indicator problem, passage to the limits and the proofs of the exact rescaling, differentiability and Hausdorff dimension statements remain paper proofs. The rational certificates are checked separately in Python.
