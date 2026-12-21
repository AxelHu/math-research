<!-- 331 geometry -->
# Smooth deformations with interior in every projection

AxelHu, with Codex · Preprint 331 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SmoothDeformations.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Every compact set in Euclidean space admits arbitrarily small smooth deformations for which all orthogonal projections of dimension strictly below the Hausdorff dimension of the set contain balls of a common positive radius for each target dimension. One deformation also works for all pinned distances above dimension one and prescribed compact families of smooth submersions. For prescribed exact-dimensional laws the inverse-image formula on a full source set holds simultaneously for arbitrary subsets of the open set of positive density.

## Lean coverage

The Lean library formalizes the two-radius light-cell estimate of Lemma 5.1.

## Formal result

Fix the target y. A `Trial` describes one source cell C after the other integration variables are fixed. Its `solution x` is the solved translation scaled by its amplitude. The full output is `output`, and `stage j` gives the output truncated at level j. Take X to be the source piece with finite measure μ. The function `near j x z` represents the indicator of z belonging to the ancestor of x. It may more generally take values in [0,1].

At each stage, integrate the product of this indicator and a cutoff on the distance of the two truncated outputs. Apply the common increasing loss function `erase j` to this integral. It incorporates the normalisation of the heavy-mass test. Multiply one minus these losses from `first` through the chosen level. The outer product stops at `last` and the inner product continues indefinitely. The switch `gate` is one on masses at least 2a, where a is the paper's uₘ.

[The Lean module](../../formal/SmoothDeformations.lean) proves the following steps.

* `Trial.Geometry.oscillation` uses the common output y, an inverse Lipschitz bound I in the solved variable, a source Lipschitz bound L at a fixed solution and cell diameter at most d. The scaled solutions vary by at most ILd.
* If translation changes have Lipschitz constant M at each tested stage, the distance between two outputs changes by at most 2MILd. The outer cutoff is supported on distances at most twice its radius rⱼ. The inner cutoff equals one through 2rⱼ + 2MILd. The bound on translated stages includes points outside C. `Trial.Geometry.pair_order` and `compare` derive the order of the integrated losses and the reverse order of the products. `Trial.Regular.weight_tendsto` identifies the infinite inner product as an actual limit.
* `Trial.Geometry.cell_bound` compares the moving inner product with the outer product at a single reference solution of outer mass below 2a. When there is no such solution the charge vanishes. For a nonnegative Jacobian factor bounded by J, the integral on the cell is at most 2Ja. This estimate takes account of the dependence of both weights on the solved translation.
* `light_cell_estimate` integrates over the remaining variables and sums across the cells. The probability space can be parametrised separately in each cell. [Statement.lean](Statement.lean) sets J = B / t^q and assumes the number of cells times a is at most D. It obtains the bound 2BD / t^q. In the paper t = tₙ₊₁ and D can be taken to be 2⁻ᵖᵐ, with the fixed volume of the remaining coordinate box absorbed into B.

`Trial.Regular` requires elementary measurability and range conditions on the raw functions. The proof derives measurability and integrability on the source. The final averaging step requires measurability of the cell integral as a function of the remaining variables. The construction of the smooth charts and random series, the change of variables giving the Jacobian and its uniform bound, the choice of constants giving the radius margin, and the later concentration and dimension arguments remain in the manuscript.

[Audit.lean](Audit.lean) checks all declarations of the project module and their transitive axiom dependencies.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build SmoothDeformations
lake env lean -j1 -DwarningAsError=true papers/smooth-deformations/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/smooth-deformations/Audit.lean
lake env leanchecker -v SmoothDeformations
```

Build the article with three passes of pdfLaTeX.
