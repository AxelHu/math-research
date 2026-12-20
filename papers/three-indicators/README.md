<!-- 210 analysis -->
# A global cost comparison for three equally weighted indicators

Preprint #210 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Exact coefficient check](../../tools/check_three_indicators.py)

At order two with three equally weighted measurable indicator tests, the largest mixture-to-assignment ratio over all spaces, tests and positive costs is

$$
21+2\sqrt3-6\sqrt2-6\sqrt6=1.2818817842\ldots .
$$

Equality requires equal costs. Theorem 1 specifies the seven nonempty membership masses up to a common factor. The mass outside the union of the tests is immaterial.

For arbitrary positive heights (reciprocal costs), sort their square roots as $x\ge y\ge z$. Write $r=1-y/x$ and $t=1-z/y$. The loss in the optimal ratio is at least $\chi(r^2+rt+t^2)/3$, with strict inequality for unequal costs, where

$$
\chi=(102\sqrt2+78\sqrt6-270-37\sqrt3)/12.
$$

The coefficient is sharp for the explicit upper bound from random priorities in Lemma 2. Its sharpness for the optimal ratio remains open. Proposition 6 gives the priority bound for any finite number of tests, positive weights and real order greater than one.

## Verification

Run from the repository root with Python 3.10+ and a standard TeX Live installation.

~~~sh
python3 -B tools/check_three_indicators.py
cd papers/three-indicators
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

Section 4 defines an explicit polynomial of degree 153. The standard-library checker computes its coefficients in the basis $1,\sqrt2,\sqrt3,\sqrt6$. It verifies that all 11,401 nonzero coefficients are strictly positive, including each cubic coefficient, and that all terms of lower degree vanish. It packs the coefficient arrays into integers with a verified carry bound. The decimal arithmetic traps both rounding and inexact results. The sign tests use integer square roots and rational bounds.

The derivation of the priority bound, comparison with the rational majorant, equality cases and limiting sharpness argument appear in the paper.

## Formal comparison and sharpness

[Lean entry](../../formal/ThreeIndicators.lean) · [Source](../../formal/ThreeIndicators/) · [Statements](Statement.lean) · [Axiom audit](Audit.lean)

The Lean library uses $x,y,z>0$ for the square roots of the three inverse costs. *K* is defined by a supremum over probability spaces and measurable tests with positive disjoint assignment cost.

| Result | Lean statements |
|---|---|
| Arbitrary finite measures and exact maxima over disjoint assignments | `integral_score`, `assignment_maximum` |
| The explicit priority bound | `score_le_clock`, `ratio_le_clock`, `K_clock` |
| Theorem 1 including strict loss, permutation invariance and attained maximum | `K_bound`, `K_strict`, `K_arbitrary`, `equal_height_maximum` |
| Equality masses and a seven-point probability space | `measurable_rigidity`, `probability_witness`, `optimal_ratio` |
| Proposition 5 | `clock_best` |
| Proposition 6 for any finite label set and real order greater than one | `Priority.priority_bound` |
| Addendum | `line_estimates`, `gamma_best`, `delta_best` |

The fixed-space theorems apply to an arbitrary Lean universe. The set used to take the outer supremum in *K* ranges over probability models on types in `Type`. The upper bound applies in every universe. The attaining example has seven points.

The coefficient checks use `decide +kernel` and a proof of soundness for two real variables. The certificate for the main inequality adds $u^3+v^3$ to the smaller side to prove strictness off the diagonal. The numerical count of 11,401 coefficients comes from the separate Python checker. Proposition 6 uses any finite distribution on label permutations, with positive probability of each admissible choice event. The proof allows arbitrary positive mixture weights before normalization. It first expands the integrand by Boolean lattice inversion and then applies weighted Hölder to the actual expected cost of disjoint priority assignments.

With Lean and mathlib v4.29.0, run from the repository root after the library is registered.

~~~sh
export LEAN_NUM_THREADS=1
lake build ThreeIndicators
lake env lean -j1 -t0 -DwarningAsError=true papers/three-indicators/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/three-indicators/Audit.lean
~~~

## Two more sharp coefficients

[Addendum](line-bounds.pdf) · [TeX](line-bounds.tex) · [Univariate checker](../../tools/check_three_clock_line.py)

For $u\ge0$ put $E(u)=(1+u)^2(G_*-G(1+u,1,1))-\chi u^2$. The addendum determines the least $\gamma$ and then the least $\delta$ such that

$$
\gamma u^3-\delta u^4\le E(u)\le\gamma u^3
$$

on the whole ray. A second upper bound gives a remainder of at most $10u^5$ after the quartic term. These statements concern the clock bound.

~~~sh
python3 -B tools/check_three_clock_line.py
cd papers/three-indicators
pdflatex -halt-on-error line-bounds.tex
pdflatex -halt-on-error line-bounds.tex
pdflatex -halt-on-error line-bounds.tex
~~~
