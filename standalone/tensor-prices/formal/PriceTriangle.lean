module
public import PriceTriangle.Letters

/-!
# Three filtrations and optimal mixed readings on a triangle

* `PhasePrices.Triangle.three_flags` is the discrete algebraic estimate.
  It uses the commutator of the normalized product of arbitrary factors.
  `weighted_cuts` removes all rationality restrictions on cut weights.
* `PhasePrices.Triangle.Projection.rank_lower` gives the integrated lower
  bound for any phase with a specified bilinear commutator, including
  degenerate forms and arbitrary joint readings across tensor powers.
* `PhasePrices.Triangle.Euclidean.exact_letter_price` computes the minimum
  integrated log alphabet increment for the canonical r elementary
  planes over any prime field, any number of copies, and arbitrary
  auxiliary sites in the whole Euclidean plane. `Euclidean.kappa_pos`
  gives strict positivity of the geometric factor.
* `PhasePrices.Triangle.Projection.fermat_zero` characterizes the
  exceptional direction measures by an affine median identity.

The reduction of general cocycles to elementary planes, the local
Fourier equivalence to edge labels, and the non-cocycle entropy bound
belong to the paper. No part of those arguments is assumed in the
elementary exact-price theorem.
-/
