<!-- 279 geometry -->
# Sharp exceptional sets for planar pinned distances below three halves

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/CircleLists.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

If the lower Hausdorff dimension $s$ of a planar probability measure exceeds $743/500$, its distance law is absolutely continuous except at a set of pins of Hausdorff dimension at most $2-s$. The same bound holds for pins whose distance set from an analytic set of dimension $s$ has length zero. Compact examples realize both bounds. For $s<2$ the distance measures in the examples have exact dimension one at all the designated exceptional pins.

The proof orders angular cutoffs in a nested family of grids. At each separation, a weighted Bessel inequality and a bound for the eighth moment control the total squared size of large singular values across the radial frequencies. A localized inverse combines the separations and recovers the required estimate for signed distance bands.

## Verification

The 140-module Lean 4.29.0 library `CircleLists` uses Mathlib. The [statements](Statement.lean) identify entry points and the [audit](Audit.lean) checks the declarations of the entire library.

- `short_list`, `spectral_excess` and `spectral_list` give finite estimates. The `Integral` versions work with square-integrable witnesses on general measure spaces. They keep orthogonality on the input side only. `Integral.eighth_windows` transfers local moment bounds to the integrated retained spectrum, using the pointwise witness hypotheses without a measurable choice of vectors.
- `Integral.gaussian_comparison` and `Integral.erase_masks` give a complex Fourier comparison on cycles for deleting factors under the stated positive reference bound.
- `Ordered.Weights.ordered_tt` proves the comparison for finite matrices and nested masks. `Ordered.Average.pin_comparison` and `Ordered.Average.spatial_small` treat averages on measure spaces with the specified local operator bounds.
- `Ordered.Hilbert.exact_scales` handles the spatial decomposition of inverse differences. `Ordered.Radial.row_hs_derivative` and `Ordered.Radial.spectral_hs` bound the Hilbert–Schmidt errors, inverse differences and derivatives from an integrated square-trace cap on the measurable spectral field and a shifted operator majorant. The integral of the scalar budget is computed exactly.
- `Parameters.recovery` verifies the final power saving by rational arithmetic, including the loss in the source estimate.

The geometry of the masks, the harmonic estimates including stationary phase and decoupling, the construction of the spectral witnesses and measurable fields for the circle transform, and the final deduction of absolute continuity and sharpness remain in the paper.

From the repository root, run

```sh
lake build CircleLists
lake env lean -t0 -DwarningAsError=true papers/circle-lists/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/circle-lists/Audit.lean
lake env leanchecker -v CircleLists
lake env leanchecker -v --fresh CircleLists
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
