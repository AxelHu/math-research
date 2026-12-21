<!-- 290 geometry -->
# Parallel pieces of planar self-conformal sets

AxelHu, with Codex · Preprint 290 · [PDF](paper.pdf) · [TeX](paper.tex)

Can a planar attractor span the plane while every finite sum still has empty interior? Yes, even with strong separation and no simultaneous conformal change to affine maps. An exponential coordinate on a square maps two horizontal pieces to opposite sides of the real axis.

* In the first system the uniform measure has dimension $s>13/25$. The normal projection has exactly two atoms. Convolution with horizontal length has dimension one, and the upper Hausdorff dimension of the self-convolution is at most one. The support of the $m$-fold sum occupies exactly $m+1$ parallel lines.
* In the second system half the mass lies on a line and half on a hyperbola. No countable union of lines carries the law. A normal projection preserves the dimension of the set while the measure has an atom in that projection.
* For a planar self-conformal set as in Theorem 1.2, some finite arithmetic sum has interior exactly when the set admits no cover by finitely many parallel lines. This part allows overlaps.

Section 4 specifies the consequences for the conjecture following Corollary 1.3 and the projection and sum statements in [Pyörälä, version 2](https://arxiv.org/pdf/2511.14493v2#page=3). Section 5 compares the criterion with [Feng and Wu, version 1](https://arxiv.org/pdf/2006.12058v1#page=3). The hypotheses about lines matter. Both examples have positive mass on at least one line. Neither is an example under a zero-mass assumption for every line.

## Lean scope

The library `TwoLines` verifies the exponential example. All branch and coding formulas are explicit. It imports Mathlib and works over the complex plane with its Euclidean norm. The checks in [Statement.lean](Statement.lean) include the following results.

* `TwoLines.common_extension N` provides a bounded convex open neighbourhood of the closed square. All branches are analytic, injective, conformal and Lipschitz there with constant at most 1/20. They map that neighbourhood into the open square. `TwoLines.f_fderiv_lipschitz` controls the real derivative on the whole closed square. `TwoLines.strong_separation` refers to images of the closed square.
* `TwoLines.totally_nonlinear N g hg` rules out simultaneous real-affine intertwining for every map `g` that is conformal at all points of the open square, in either orientation. The proof compares the two fixed-point multipliers with the multiplier of a mixed two-cycle. It does not require global injectivity of `g`.
* `TwoLines.eq_attractor`, `TwoLines.full_affine_span`, `TwoLines.no_circle` and `TwoLines.two_levels` cover uniqueness of the compact attractor and its geometry. Invariance here means the full union equation. Its m-fold sum occupies exactly m+1 horizontal levels and has empty interior.
* `TwoLines.law_stationary` and `TwoLines.law_support` give an explicit uniform probability and identify its support. The construction uses a half-open interval with Lebesgue measure and base-2N digits. The lower bound for positive-mass Borel sets follows from the Hölder inverse of this coding. The upper bound uses level covers and the exponential chart. `TwoLines.law_dimension_bounds` and `TwoLines.law_dimension_1024` give the two logarithmic bounds and the strict rational bounds in the paper.
* `TwoLines.projected_law` identifies the balanced two-point law. `TwoLines.conv_segment_dimensions` proves that both Hausdorff dimensions of the convolution with normalized length on any nondegenerate horizontal segment equal one. The comparisons in `TwoLines.Gaps` use the upper Hausdorff dimension of the image or convolution against the lower dimensions of the inputs. The projection and segment gaps hold for all positive N. The self-sum and self-convolution gaps hold for N at least 563.
* `TwoLines.law_exact` proves that the almost-sure local dimension of the coded probability equals the logarithm of the alphabet size divided by the mean negative log derivative in the real coordinate. Its proof includes the pointwise ergodic argument, distortion estimates and the passage from cylinders to arbitrary radii. `TwoLines.ExactDimensional.dimensions` identifies this limit with both Hausdorff dimensions for any exact-dimensional probability on the plane.
* `TwoLines.segmentLaw_unique_tangent` computes the unique tangent distribution of normalized length in any direction. It is the point mass at normalized length on the corresponding central chord of the closed square. The time averages live in the space of probabilities on probabilities with its weak topology. `TwoLines.segmentLaw_tangentRegular` gives tangent regularity. `TwoLines.exact_convolution_of_finite_heights` gives exact dimension one for the convolution of horizontal length with any probability supported on finitely many horizontal lines.
* `TwoLines.exponential_witness` and `TwoLines.not_affineSupportProposal` exhibit and verify the planar obstruction to the proposed identity under exclusion of full mass on a proper affine subspace. Each of the two lines has mass one half. `TwoLines.projection_witness` checks the normal projection, and `TwoLines.self_sum_witness` uses the interpretation that each entire factor would have to lie on one member of a parallel pair.

The local mass and scenery statements use closed squares in the plane. The Lean library treats the exponential example. The product dimension identity used for the cubic example, the cubic example itself, the general characterization of arithmetic thickness and the comparisons with the literature remain in the paper.

The namespace-wide [Audit.lean](Audit.lean) checks dependencies against the three standard Lean axioms and checks for unsafe declarations and dependencies on compiler-generated partial recursion auxiliaries.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build TwoLines
lake env lean -j1 -t0 -DwarningAsError=true papers/two-lines/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/two-lines/Audit.lean
lake env leanchecker -v TwoLines
python3 -B -O papers/two-lines/checks/verify.py
```

The [library](../../formal/TwoLines.lean) contains 70 modules including the root. The [finite checks](checks/verify.py) use standard-library integer and rational arithmetic for chart margins, separation and the dimension bounds. The arguments in the paper do not depend on these calculations being run.
