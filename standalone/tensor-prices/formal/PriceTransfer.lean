module
public import PriceTransfer.Kernel
public import PriceTransfer.Main

/-!
# Two-sided transfer for products of phases

All declarations are in `PhasePrices.Transfer`. The main analytic result
is `canonical_transfer`. It compares products in two arbitrary additive
coordinate systems on one finite abelian group. For a letter group W
of size at most 2^d the exponent is

  ∑ⱼ [(2d + 2 exp(2) |W|) kⱼ εⱼ² − (1 − exp(−2))/8 ∑ᵢ uⱼᵢ].

Here kⱼ is the size of either information set of the retained quotient
at level j. The deficit u is one minus the best squared modulus of the
average of the two phase factors after a translation. The level
hypothesis is 2 exp(1) εⱼ ≤ 1. The theorem admits zero-size layers and
a last unrestricted residual factor on each side.

## Analytic steps checked

* `Common.bound` splits the global Hellinger weights along a bijection.
  The argument includes zero pushforward masses. `sum_future` sums the
  earliest weight first with both predictions fixed by the strict tails.
* `product_affinity` and `projected_fourier` prove the quantitative
  affinity bound by two information sets. The latter uses actual
  Fourier coefficients and sums the discarded factors in square.
* `Projections.common` derives the two prediction rules from the
  extensions. `matched_coordinates` constructs the full dual bijection.
* `stage_insert` and `Projections.symbol_mean` identify the physical
  multiplier chain with the exponential polynomial on contributing
  frequency lists. `three_lines` proves the interpolation step using
  the finite strip bound and Mathlib's Hadamard theorem.
* `layer_energy`, `stage_energy` and `physical` give the transfer from
  general mask bounds. `Code.coverage` constructs the covering weights
  by duality. `canonical_fibre` proves the deterministic mask estimate
  using the character relation code. `mask_decay` averages it with the
  exact independent Bernoulli distribution.
* `slice_product` and `full_transfer` give an alternative route when
  explicit free coordinates of the slices are available. It costs K
  instead of 2 d k in the first term, where K is the number of extra
  omitted slots. This is a separate conditional result.

## Interface with the paper

The finite linear algebra before the interpolation estimate is input
data. Supply the two additive projections in `Projections`, their common
label map on the retained coordinates and two disjoint information sets
on the kernel. `Code.ofKernel` constructs minimum representatives and
checks all translated fibres. The theorem `canonical_transfer` takes no
mask, affine-slice witness or analytic endpoint bound as a hypothesis.

The construction and size estimates for the geometric quotient and
the two information sets from the original matrices remain on paper.
So do the level selection, removal of nearest quadratic classes, final
phase test, and deduction of the regularized comparison of lists.
The formalized argument starts with matched, normalized coordinates
and small unit phases. It also covers finite abelian letters outside
the prime-field setting whenever the stated quotient data exist.
-/
