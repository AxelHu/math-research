<!-- 158 additive -->
# Common differences of filtered semifield graphs

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SemifieldMarkers.lean) · [Sharpness statement](SharpStatement.lean) · [Progression statement](ProgressionStatement.lean) · [Finite graph bound with density input](FiniteGraphStatement.lean) · [Audit](Audit.lean)

Take two quadratic Sidon graphs from symmetric bilinear products without zero divisors. If the common input directions exceed half the upper dimension, the paper gives a lower bound on the number of common nonzero differences remaining after filtering and labelling. At exactly half dimension, one linear trace filter can exclude all common differences.

- Over a growing coefficient field of fixed odd characteristic, the lower graph permits arbitrary thinning and arbitrary labels within the quantitative budgets. The upper graph permits bounded-degree trace filters and bounded-degree prime-coordinate labels. The rectangular variant requires affine-linear filters.
- The progression estimate allows the tests on the step to vary arbitrarily with the centre. No field multiplication law is needed for the determinant argument.
- This is an obstruction for a particular way of combining layers, not an upper bound for general infinite Sidon sets. The coefficient-field regime differs from [the earlier inversion result](../reciprocal-projections/).

## Verification

**Selected steps, not an end-to-end proof.** Lean proves primeness of a homogeneous form with only the origin as a rational zero below twice the variable count, the numerator cancellation with a smaller denominator, the three-way diagonal bound (including a separated mask), and the matched-step identity. Lean now proves both directions of the midpoint equation, existence and uniqueness of the upper midpoint, its invariance under nonzero rescaling, and injectivity of the ordered lower differences used in the finite-count argument. It also gives the full half-dimensional example: an actual half-degree subfield exists, a nonzero absolute-trace test vanishes on it and attains one above it, both graphs are Sidon, and their nonzero difference sets are disjoint. Section 4’s progression-count lemma is verified in all dimensions: Lean expands the actual finite-field progression indicator, groups by each low-degree coordinate block, reduces the centre-dependent tests modulo the finite-field evaluation identities, proves the precise monomial-count cap, and counts surviving ordered progressions via the centres admitting a nonzero step. For the final affine average, Lean verifies that the test degrees do not increase under restriction, that all nonzero step fibres have the same size, and that affine-chart survivors count the actual ambient survivors with the precise multiplicity. The standalone statement includes the paper’s factor (p^a−1)/(p^u−1) and its original monomial-count threshold. Lean also constructs the two upper filter tests and the label-equality test from the actual input polynomials, proves their d(2t+s) budget, and sums the resulting lower bounds across any finite line/label classes when their outputs are injective. The generating-function bound on the monomial counts is verified. The finite graph lower bound is verified with the eligible-centre density as its remaining numerical input. Lean constructs the geometric direction/line/label classes, checks their exact counts, sends their ordered progressions to actual common nonzero differences injectively, and derives the stated prefactor and label loss. The finite Fourier inversion, Parseval and second-moment steps are also verified, including the factor p^t and the exceptional-partner contribution. The count uses the same density on projective and all nonzero directions, proved by an explicit rescaling equivalence. The resulting lower bound for the actual graph differences is checked conditional on two estimates: the number of exceptional direction partners and the bound on the other exponential sums. Lean also proves the actual exponential monomial loss (including positive constants independent of the dimension), the finite-field exceptional-count bound once a varying rational coefficient is available, and zero correlation for a nontrivial character of a surjective affine map. Constructing the varying coefficient of the manuscript pencil, the ordinary nonlinear exponential-sum estimate, and the final asymptotic positive bound remain outside Lean.

From the repository root with the pinned Mathlib cache:

~~~sh
lake build SemifieldMarkers
lake env leanchecker --fresh SemifieldMarkers
lake env lean -t0 -DwarningAsError=true papers/semifield-markers/SharpStatement.lean
lake env lean -t0 -DwarningAsError=true papers/semifield-markers/ProgressionStatement.lean
lake env lean -t0 -DwarningAsError=true papers/semifield-markers/FiniteGraphStatement.lean
lake env lean -t0 -DwarningAsError=true papers/semifield-markers/Audit.lean
~~~
