# Lean proofs for the two finite arguments of preprint 204

[Statement.lean](Statement.lean) gives the hypotheses and conclusions in elementary notation. The [library](../../formal/EvenCotangentTop.lean) imports the graph results of [preprint 198](../plane-diagonals/), which in turn use [preprint 196](../line-arrangement-cutoff/).

## Detecting two saturated lines

Write $h=e-t-2$. A graph records omitted nodes. Each $a_i$ counts free inputs on line $i$. The first example in the statement file starts from the degree bounds, the corrected degree sum and the number of distinct exchanges available at each empty vertex, with $2q+2=t^2$. The conclusion gives two distinct lines with $t-1$ chosen nodes each and their common node omitted.

- [Residual.lean](../../formal/EvenCotangentTop/Residual.lean), [Collect.lean](../../formal/EvenCotangentTop/Collect.lean), [Transfer.lean](../../formal/EvenCotangentTop/Transfer.lean) and [Hub.lean](../../formal/EvenCotangentTop/Hub.lean) treat the corrected degree sum $3n-2$. The exchanges keep track of which vertices can become low and of the high neighbors that remain after collecting the low vertices at a common target.
- [Ordinary.lean](../../formal/EvenCotangentTop/Ordinary.lean) and [Shapes.lean](../../formal/EvenCotangentTop/Shapes.lean) classify the possible high vertices. [Freeze.lean](../../formal/EvenCotangentTop/Freeze.lean) excludes two universal centers by replacing a vertex of the chosen clique. [Joint.lean](../../formal/EvenCotangentTop/Joint.lean) reduces the original question to a single eight-vertex pattern when $t=6$.
- [Number.lean](../../formal/EvenCotangentTop/Number.lean) constructs the eight labels. [Paths.lean](../../formal/EvenCotangentTop/Paths.lean) verifies all ten exchanges, the excluded alternatives, the common endpoint, distinct abscissas and the two rational products. [Interpolation.lean](../../formal/EvenCotangentTop/Interpolation.lean) derives the ratio from the three evaluations of an affine form times four fixed double factors. The argument works even if some intermediate value vanishes.
- [DoubleLine.lean](../../formal/EvenCotangentTop/DoubleLine.lean) combines these proofs. For $t$ different from 6 the graph hypotheses alone suffice. At $t=6$ the extra input `EightInput` asks for the supported evaluations, the affine interpolation formula and distinct path products for a configuration with the given labels. The rejection of forbidden graphs follows from the graph bounds and absence of the desired pair. The rational sample witnesses distinct products. The open condition for a general arrangement and the passage from geometric sections to these inputs are proved in the paper.

## The seven-line certificate

[SevenRows.lean](../../formal/EvenCotangentTop/SevenRows.lean) defines the 48 rows on the 63 coefficients by composing the five interpolation equations in factored form. The seven terms in each row come from two chains of three terms and the remaining value at candidate 2. [Units.lean](../../formal/EvenCotangentTop/Units.lean) checks the divisors and substitution signs.

The selected columns are numbered $0,1,\ldots,45,48,51$. [SevenData.lean](../../formal/EvenCotangentTop/SevenData.lean) stores the selected matrix and three triangular matrices in radix 10000, with the first column in the lowest digit. The kernel checks all selected entries against the row formulas. [SevenCheck.lean](../../formal/EvenCotangentTop/SevenCheck.lean) checks the packed products and [Packed.lean](../../formal/EvenCotangentTop/Packed.lean) proves that the digits recover the individual dot products without carries. [Seven.lean](../../formal/EvenCotangentTop/Seven.lean) proves $PM=LU$ over $\mathbf F_7$ and hence $\det M=1$.

[SevenRank.lean](../../formal/EvenCotangentTop/SevenRank.lean) gives nullity 15 for a system of 48 equations on 63 parameters over a field containing the coefficient ring, provided that reduction of its indicated minor gives this matrix. The last example in the statement file yields the corresponding upper bound for an injective system of restrictions satisfying those equations. The geometric construction of the equations, their identification with the specialized row formulas and the remaining arguments on plane curves and Jacobian schemes are in the paper.

## Verification

Use the repository's Lean toolchain and mathlib version. The table check uses the accompanying Python script only to reproduce the data. All Lean proofs can be checked independently.

~~~sh
lake build EvenCotangentTop
lake env lean -j1 -t0 -DwarningAsError=true papers/even-cotangent-top/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/even-cotangent-top/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v EvenCotangentTop
python3 -B tools/check_even_cotangent.py
python3 -B tools/check_even_cotangent_tables.py
~~~

The [audit](Audit.lean) checks all declarations in the twenty modules and traverses dependencies. The arithmetic uses kernel reduction. No native decision procedure is used.
