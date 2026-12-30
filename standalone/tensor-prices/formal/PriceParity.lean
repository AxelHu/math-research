module
public import PriceParity.Conclusion

/-!
# Parity of affine phase comparisons and reversal of cycles

The monoid `PhasePrices.Parity.States L` is defined on finite vector
alphabets over the scalar field of the readout matrix L. Equality
is existence of an invertible affine change of alphabet, up to a sum
of individual readout phases. Its addition is the actual Cartesian
product of alphabets with sum of the two phases. The phases take
values in the full additive circle.

* `cancel_crossed` and `cancel_repeated` solve the feedback equation
  for a nonlinear component by the cubic transfer dichotomy.
* `power_bijection` extracts a full matching of the nonlinear slots
  from a comparison of repeated products.
* `matching_law` recovers the remaining quadratic pencils by counting
  constrained transfers. The proof uses finite inclusion-exclusion.
* `hyper_cancel` cancels a hyperbolic pair from arbitrary backgrounds
  by strict positivity of a sum of subgroup averages on the group of
  phase classes. Both counting arguments are characteristic-free.
* `match_admissible`, `shear_identity`, `Admissible.double` and
  `absorption` realize the required two-copy changes in characteristic
  two. In odd characteristic `MatchAt.odd` and `double_pairing` use
  a power square root and two commuting operator squares.
* `phase_power` and `phase_cycle` derive the parity and edge-reversal
  conclusions under scalar second-difference detection. For spanning
  prime-field readouts see `prime_power` and `prime_cycle`. The separate
  `PriceParityLink` connects these statements to extension-field detection.

The inputs and outputs here concern actual affine phase comparisons.
The upstream reduction from local unitaries, the spectral or rank costs
of mixed states, and the classification of minimizing catalysts are
outside this library.
-/
