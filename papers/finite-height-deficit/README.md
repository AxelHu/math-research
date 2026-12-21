<!-- 220 analysis -->
# The cost of restricting test heights

Preprint #220 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Numerical checks](../../tools/check_finite_height_deficit.py) · [Lean](../../formal/FiniteHeightDeficit.lean)

For nonnegative tests, compare the cost of a weighted mixture with the best assignment of disjoint sets. A height budget limits the number of distinct positive values of each test. Zero is free. Each test may use a different set of heights.

## Results

For a finite or countable mixture of finite entropy, the loss from limiting each test to $m$ heights is at least a positive constant depending only on $q>1$, times

$$
\frac{1-\sum_i\lambda_i^2}{m^4(1+H)}.
$$

For two tests let $\varepsilon$ be the smaller weight, $T=1+\log(1/\varepsilon)$ and $k=ab$ the product of their two height budgets. Uniformly over both weights and budgets, the gain above one has order $\varepsilon\min(k,T)$ and the remaining loss has order

$$
\frac{\varepsilon T^3}{(k+T)^2}.
$$

Theorem 2 gives the leading coefficient for $k/T\to\infty$. Theorem 3 gives both asymptotic equivalents as the smaller weight tends to zero, uniformly in the budgets. At equal weights and order two, Proposition 7 gives the exact optimum when one test has one height. It also proves that budgets $(1,6)$ and $(2,3)$ have different optima despite having the same product.

[Addendum on one-column height budgets](README-one-column.md) · [Finite checks](../../tools/check_one_column.py)

## Verification

Run the following commands at the repository root. The Python checker uses the standard library in Python 3.11 or later.

~~~sh
python3 -B tools/check_finite_height_deficit.py
cd papers/finite-height-deficit
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The six endpoint sign tests and all fifteen interval comparisons in Proposition 7 use exact integer and rational arithmetic. The other examples are numerical diagnostics. They include an explicit product grid at equal weights, a direct recursion for three real orders, and a separate cancellation-free calculation at order two.

## Formal scope

The [standalone statements](Statement.lean) and [audit](Audit.lean) accompany the following Lean results.

- [Columns](../../formal/FiniteHeightDeficit/Columns.lean) proves the integrated pair estimate used in Theorem 1. For two nonnegative integrable columns $U,V$ after raising heights to $\beta$, finite level sets $A,B$, and an arbitrary integrable contribution $W$ from the other labels, assume the normalized support is bounded by $(x^p+y^p+s)^{1/p}$ on the square $[1,2]^2$. Here $s\ge0$ is the sum of the other powered coordinates. The integral of its deficit over this square is at least

$$
\frac{(p-1)(2^p+2^p+s)^{1/p-2}}{512(1+|A||B|)^2}.
$$

  [Square](../../formal/FiniteHeightDeficit/Square.lean) accepts a prescribed finite set of ratios and proves the sharper intermediate grid bound. The proof includes the cell count, mixed derivative, continuity, and the integrations over the cells.
- [Local](../../formal/FiniteHeightDeficit/Local.lean) proves both weighted interval bounds in Section 4 under the indicated convexity or concavity after quadratic correction. It derives the constants $1/24$ and $1/12$ and the sum-of-cubes estimate.
- [Curvature](../../formal/FiniteHeightDeficit/Curvature.lean) proves the strict concavity of $\Phi_q$ on positive arguments. [Profile](../../formal/FiniteHeightDeficit/Profile.lean) proves its formula and strict increase.
- [Product](../../formal/FiniteHeightDeficit/Product.lean) proves that the geometric crossings in Section 5.2 fit into the two height sets. [Envelope](../../formal/FiniteHeightDeficit/Envelope.lean) gives the atomic sum and the dual bound of the resulting piecewise linear function, using the weighted chord comparison from [#202](../two-indicators/README.md).
- [Six](../../formal/FiniteHeightDeficit/Six.lean) excludes every two-by-three ratio representation in the six rational windows of Proposition 7. [Slots](../../formal/FiniteHeightDeficit/Slots.lean) also checks the polynomial signs.

The library does not formalize the Fréchet averaging and summation over pairs, the passage to the asymptotic limits, the smooth tail construction of Section 4, the trigonometric reduction in Proposition 7 or its final numerical gap. These arguments are in the paper.

The target uses Lean and mathlib v4.29.0. With the target registered, run from the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build FiniteHeightDeficit
lake env lean -j1 -t0 -DwarningAsError=true papers/finite-height-deficit/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/finite-height-deficit/Audit.lean
lake env leanchecker -v FiniteHeightDeficit.Grid FiniteHeightDeficit.Mixed \
  FiniteHeightDeficit.Normal FiniteHeightDeficit.Deficit FiniteHeightDeficit.Regular \
  FiniteHeightDeficit.Area FiniteHeightDeficit.Tiles FiniteHeightDeficit.Square \
  FiniteHeightDeficit.Columns FiniteHeightDeficit.Intervals FiniteHeightDeficit.Local \
  FiniteHeightDeficit.Slope FiniteHeightDeficit.Profile FiniteHeightDeficit.Curvature \
  FiniteHeightDeficit.Chord FiniteHeightDeficit.Chain FiniteHeightDeficit.Envelope \
  FiniteHeightDeficit.Product FiniteHeightDeficit.Slots FiniteHeightDeficit.Windows \
  FiniteHeightDeficit.Six FiniteHeightDeficit
~~~

The independent audit scans every local declaration, including generated declarations. It rejects unsafe constants, local axioms, and any transitive axiom beyond propositional extensionality, classical choice and quotient soundness.
