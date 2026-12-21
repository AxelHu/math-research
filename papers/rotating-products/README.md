<!-- 266 geometry -->
# Low-order dimensions with arbitrary rotations

AxelHu, with Codex · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/RotatingProducts.lean)

Consider a finite system of contracting similarities with arbitrary overlaps and orthogonal parts. Use the affine span of the attractor. Let the closed rotation group be $K$, with identity component $H$. The finite graph of components $K/H$ keeps track of a moving frame. The edge maps have rotations in $H$.

For $0\le q<1$ the projected measure has a grid dimension
$$
D_q=\sup_{\sigma\text{ ergodic}}\left[\inf_{V}\left(\dim V+\frac{R_V(\sigma)}{\chi(\sigma)}\right)
   -\frac{q}{1-q}\frac{J(\sigma)}{\chi(\sigma)}\right].
$$

- The trial laws are stationary ergodic path laws on the graph. A connected group needs only the full shift on letters.
- The inner test ranges over all $H$-invariant subspaces. $R_V$ is the entropy rate of exact affine products on the quotient in the chosen frames. It includes the linear part. $\chi$ is mean logarithmic contraction.
- $J$ charges the original spelling by relative entropy rate against the reference law. The latter is positive on every word and obeys the uniform block condition in Section 1. It can be nonstationary.
- At zero the formula gives Hausdorff, packing and both box dimensions. The proof realizes near-optimal values with independent word systems. The score need not be the dimension of an individual dependent trial law.

## Tests using the translations

Sections 8 and 9 give a second formula. On the original alphabet let $M_{k,n}$ be the largest probability that the translation of the length-$n$ product lies in an affine $k$-flat. Use the same spelling cost, and replace the inner quantity by
$$
\liminf_n \min_{0\le k\le d}\left(k-\frac{\log M_{k,n}}{n\chi}\right).
$$
The limsup gives the same optimized value. One may also use the least Rényi entropy of the translation modulo a real $k$-plane in place of $-\log M_{k,n}$. For inner orders $\alpha_n\ge1$, the sharp universal condition for the limsup formula is $n(\alpha_n-1)\to\infty$. The liminf only requires this along a subsequence. In dimensions at most three every such sequence works. In dimension four a rational system already gives a counterexample for Shannon entropy.

Section 10 applies the connected irreducible case to the examples of [Preprint 260](../holomorphic-spectra/README.md). The endpoint of the strict interval and both one-sided slopes have the stated errors of order $1/k$ in every dimension.

## Verification

The translation formula, the change of inner order, the four-dimensional example and the endpoint application in Sections 8–10 are proved in the paper. The Lean coverage below concerns the proof of the graph formula.

The [statement file](Statement.lean) and [audit](Audit.lean) cover the following exact steps. They use Lean and
mathlib 4.29.0. The ergodic, geometric and arithmetic parts of the
dimension formula are proved in the paper.

## Matrix quotient from the original matrices

Take nonsingular $n$-by-$n$ matrices $A,B$ over a normed field.
For $A$ let $m_i$ be the largest modulus of an $i$-rowed minor,
with $m_0=1$. Define $m'_i$ for $B$. In
**PivotCharts.intrinsic_quotient** assume $m_i$ and $m'_i$ are
comparable in both directions with factor $C\ge1$.
For each $1\le i<n$ with
\[
       m_i^2 > C m_{i-1}m_{i+1}
\]
supply an exterior vector $v_i$ and a nonzero coordinate $u_i$ of
that vector. These have to satisfy
\[
 m_i \|(\wedge^i A^{-1})v_i\|_\infty\le C|u_i|,\qquad
 m'_i \|(\wedge^i B^{-1})v_i\|_\infty\le C|u_i|.
\]
Then every entry of $B^{-1}A$ has norm bounded by a positive constant
depending only on $n,C$. A largest coordinate is allowed. Each witness
can be any alternating form on covectors and need not be decomposable.
The tests for distinct degrees are independent. A single larger $C$
absorbs separate comparison, witness and gap constants.

**PivotCharts.profile_quotient** allows two supplied size sequences
comparable to the respective maximum minor norms. The test, comparison
and threshold then use the supplied sizes. The independent statement
**PivotChartsStatement.lemma_3_1_matrices** spells out both inequalities
against actual minors, including attainment of a lower bound, and
evaluates each test on tuples of rows of the actual inverse.
Neither statement takes a diagonal factorization as input.

### Constructing the coordinates

**PivotCharts.factorial_chart** gives sorted diagonal entries and two
bases with inverses. All four matrices have entries bounded by $n!$.
**PivotCharts.unit_chart** gives bound one for a norm satisfying the
strong triangle inequality. The recursion chooses a largest pivot,
splits off its Schur complement and handles the zero matrix separately.
The determinant hypothesis excludes zero diagonal entries at the end.

**PivotCharts.diagonal_size** proves exact equality on a sorted
diagonal. The proof uses the unique possible nonzero permutation of
a diagonal minor. **PivotCharts.size_comparison** compares sizes with
products of the first diagonal moduli. It uses multilinearity on rows
and transposition on columns. **PivotCharts.Cut.transfer** passes a
gap through any size comparison of factor $H$, increasing the threshold
by a factor $H^4$.

The argument works over all normed fields. It uses maximum minor sizes
throughout. The identities for Euclidean singular values and the exact
second exterior norm ratio in Section 3 remain in the paper.

### Exterior estimates in diagonal coordinates

**RotatingProducts.quotient** gives an explicit bound using supplied
charts, and **RotatingProducts.uniform_quotient** permits an arbitrary
nonzero coordinate for normalization. **PivotCharts** uses these results
after constructing the charts.

| Modules within RotatingProducts | Content |
| --- | --- |
| Coordinates, Witness | Multilinear expansion, largest product principle, support at a gap and column isolation. |
| Eliminate, Descent | Elimination against later columns, uniform recursion and choice of a comparable cut. |
| Alternating, Bounds | Action on alternating forms, changes of basis and a nonzero pivot in a new basis. |
| Chart, Transport | The inverse identities, diagonal products, normalization and comparison of different scales. |
| Quotient, Uniform | The whole matrix quotient, including outer bases and uniformity in the field. |

### A common flag

[ExteriorConverse](../../formal/RotatingProducts/ExteriorConverse.lean)
proves the converse and the simultaneous version. Under the large-gap
tests for a fixed first matrix and any family of comparable second
matrices, one basis supplies witnesses at every degree for the entire
family. Its first $i$ columns give the degree-$i$ test. Both the basis
and its inverse have entries bounded by $n!$. In
**ExteriorConverseStatement.simultaneous_flag**, the coordinate used
at each degree is chosen before the second matrix.

## The first nonzero Taylor coefficient

This package proves the algebraic step in Section 6.2. Its entry point
is **GuardTaylor.first_difference**. It uses multivariate formal power
series, finite matrices and fields. The variables, number of matrix
coordinates and number of basis elements are independent parameters.

### Statement

In the paper the state follows
$x_{i+1}=A_i^{-1}(x_i+\Delta_i)$, indexed here starting at $i=0$.
The Lean parameter named `A` is the **inverse** action in this
formula. The hypotheses give a left inverse over the formal series
ring at each step, the zero terminal state and vanishing differences
before a specified position $i_0$.

One coordinate $z$ of $A_{i_0}^{-1}\Delta_{i_0}$ is represented by
cleared numerator polynomials in a finite basis. The basis values
are independent over the original polynomial ring before specialization.
A polynomial table of cleared structure constants gives their generic
product law and its specialized version on a regular branch. The
specialized coefficient field may be larger. The specialized basis row
needs a coordinate equal to one. The theorem does not assume its
independence after specialization.

With $r$ variables, $f$ basis elements, numerator degrees at most $H$
in each variable and total table degree at most $D$, Lean proves all
of the following.

- The difference at $i_0$ is nonzero.
- There is a multi-index of total degree at most $f(rH+D)$, of least
  degree among all nonzero coefficients of all the differences.
- For this multi-index, let $j\ge i_0$ be its first occurrence.
  Every state vanishes in lower degrees. The selected coefficient of
  each state follows the matrix recurrence at the constant matrices.
- There is a single state coordinate after step $j$ which stays
  nonzero in **every** embedding of the coefficient field. The
  selected multi-index and first index $j$ are unchanged, and the
  terminal state stays zero.

### Argument and files

**Vanishing** proves the coefficient rule at the least nonzero degree
using the finite antidiagonal formula. **Shift** proves translation
invariance of total degree and nonvanishing. **Determinant** turns a
regular row into a divisibility identity by multiplying by the adjugate.
**Multiplication** constructs the cleared multiplication matrix and rules
out a nonzero kernel vector over the polynomial ring. **Branch** transports
the resulting determinant to the coefficient field of the chosen branch.
The argument needs only that one branch for the divisibility test.

**States** handles matrix recurrences, **Minimum** chooses the degree
and the first occurrence separately, and **Embeddings** transports them
together with the chosen state coordinate. **FirstDifference** combines
these facts and converts individual variable degrees to total degree.
The independent statement expands the polynomial table and the embedding
conclusions.

The physical and non-Archimedean growth estimates, the deduction of
the numerator degrees from the first-list valuations, convergence of
analytic branches, existence of the field presentation, integrality at
discarded primes and the final product-formula contradiction remain in
the paper.

## Reproduction and scope

Run from the repository root in the pinned environment.

~~~sh
paper=papers/rotating-products
lake build RotatingProducts
lake env lean -j1 -t0 -DwarningAsError=true "$paper/Statement.lean"
lake env lean -j1 -t0 -DwarningAsError=true "$paper/Audit.lean"
lake env leanchecker -v RotatingProducts
lake env leanchecker --fresh -v RotatingProducts
python3 -B "$paper/checks/check-guards.py"
~~~

The audit visits all 39 local modules including generated constants.
It allows only `propext`, `Classical.choice` and `Quot.sound`.
The [two exact-arithmetic checks](checks/README.md) test possible
simplifications of Sections 5 and 6.
