<!-- 202 analysis -->
# Optimal costs for two indicator tests

Preprint #202 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Exact arithmetic](../../tools/check_two_indicators.py)

Two tests $T_i$ have costs $d_i>0$ and heights $h_i=1/d_i$. For a prescribed probability vector $\lambda$ and $q>1$, write $p=q/(q-1)$ and $\beta=1/p$. Compare the mixture and the best disjoint assignment by

$$
N=\left(\int(\lambda_1h_1\mathbf1_{T_1}+\lambda_2h_2\mathbf1_{T_2})^\beta\,d\mu\right)^q,
\qquad
D=\sup_{E_i\subset T_i,\ E_1\cap E_2=\varnothing}\sum_{i=1}^2 h_i^{q-1}\mu(E_i)^q .
$$

Take the supremum of $(N/D)^{1/(q-1)}$ over spaces and tests with positive disjoint cost. For equal costs the sharp value is

$$
 K_{\rm unit}=1+(\lambda_1^\beta+\lambda_2^\beta-1)^p.
$$

For arbitrary positive costs Theorem 1 gives the precise value by maximizing a strictly single-peaked function of one variable. Equation (15) is strictly monotone, so bisection suffices. If $\lambda_1>\lambda_2>0$, arbitrary costs give a **strict gain**, with a unique optimizing ratio $1<d_1/d_2<\lambda_1/\lambda_2$. For equal positive weights only equal costs attain the optimum. The maximizing models need just three atoms.

## Choosing the weights too

The two sharp constants decrease strictly as the weights move away from equality. In the general measurable test setting of [preprint #175, Sections 2 and 9](../critical-tubes/paper.pdf), Theorem 3 gives the optimal comparison of the density cost with $D$ for two tests covering the space. The exact factor is

$$
 \left[1+(2^{1/q}-1)^p\right]^{q-1}.
$$

Equality requires equal costs and fixes the three nonempty membership masses up to scaling. These results concern two measurable indicators. They do not assume that the tests arise from a geometric tube family.

## Verification

Run the checker from the repository root with Python 3.10+ and its standard library.

~~~sh
python3 -B tools/check_two_indicators.py
cd papers/two-indicators
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The script checks the rational strict example and uses rational endpoints verified by integer powers to enclose 35 optima at seven orders. The signs at the interval endpoints isolate the peak by Lemma 2. All statements for real orders are proved in the text.

## Lean coverage

[TwoIndicators](../../formal/TwoIndicators.lean) proves the maxima in Theorem 1
on actual probability spaces for every real order $q>1$ and positive
weights summing to one. The [independent statement checks](Statement.lean)
give the exact interfaces. All notation below follows the paper.

* `Model` proves the endpoint maximum for any set of admissible
  intersection fractions containing both endpoints. `Paths` realizes
  the scaled variables and proves both sides of the support reduction.
* `Chord`, `Scale`, `Ends` and `Stationary` establish the strict
  comparison of chord slopes. The proof uses the Cauchy mean value
  theorem in place of the weighted-integral comparison in Lemma 2.
* `Deriv`, `Signs`, `Peak` and `Location` give the unique interior
  critical point, strict monotonicity on both branches, and the strict
  location between $1/2$ and the larger first weight.
* `Equal`, `Optimum`, `Comparison` and `Rigidity` prove attainment,
  determine the maximizing scaled coordinates, and compare the optimal
  costs. `Raw` proves the unnormalized score formulas, including disjoint
  supports. `Witness` proves a strict improvement for the rational example
  via a rational supporting direction.
* In `Data`, only the scaled nonnegative masses are inputs. The overlap is
  either positive in both coordinates or zero in both. The zero-denominator
  case is excluded. Restricting to `Feasible` imposes $D\leq1$ and positive
  overlap. The equality cases in `Rigidity` use this normalization.
* `Measure` and `Assignment` split the Bochner integral and compute
  the disjoint supremum over all pairs of disjoint measurable subsets
  on any finite measure space. `Reduction` gives the upper bounds
  there. `Atoms` constructs a three-point probability measure for an
  arbitrary normalized positive-overlap model. `Probability` proves
  both `IsGreatest` statements for actual probability spaces.
  `Attainment` forces positive intersection and the optimal height
  ratio in every measurable equality case.

The variational identity of preprint #175, zero mixture weights
and Theorem 3 are outside this library. The interval enclosures are checked separately
by the Python script.

With the repository toolchain and mathlib v4.29.0, run

~~~sh
export LEAN_NUM_THREADS=1
lake build TwoIndicators
lake env lean -j1 -t0 -DwarningAsError=true papers/two-indicators/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/two-indicators/Audit.lean
lake env leanchecker -v TwoIndicators
~~~

The [audit](Audit.lean) traverses every declaration in the proof library
and checks transitive axiom dependencies against `propext`,
`Classical.choice` and `Quot.sound`.
