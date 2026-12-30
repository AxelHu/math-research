module

public import PriceImaginary.Results

/-!
# First complex observations over finite fields

* 'PhasePrices.Imaginary.affine_family' covers all full affine lists
  with q + 1 = 2sk and k ≥ 3, including q = 5 and all nonsquares.
* 'PhasePrices.Imaginary.roots_family' covers the evaluation group
  of order 2k whenever 2k divides q − 1 and k ≥ 3.
* 'PhasePrices.Imaginary.FirstAt' states the normalized grouped result
  in matched-table coordinates, with all absolute moments included.

The separate estimates for local overlap and prices are not assumptions
or conclusions of this library.
-/
