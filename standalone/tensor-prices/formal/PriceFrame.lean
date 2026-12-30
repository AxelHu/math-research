module
public import PriceFrame.Fibres
public import PriceFrame.Scale

/-!
# PriceFrame

PhasePrices.Frame.full_transfer proves the global comparison bound
for two arbitrary invertible matrices over any finite field acting on a
finite module W. The expectation is over the original input slots.
For every ordered level other than the unused band, the unit factors
are within ε of one, where 2 exp(1) ε ≤ 1. The unused band carries an
arbitrary bounded joint factor on each side. If |W| ≤ 2^d the exponent is

    4 (d + exp(2) |W|) ∑ mⱼ εⱼ² − (1 − exp(−2))/8 ∑ uᵢ,

where mⱼ is the rank of the original row differences through level j
and uᵢ is the exact shift deficit. Assigning the unused band last
excludes its row errors from every charged prefix. Empty levels and
zero-dimensional letter groups are allowed.

* Packing.exact and two_sets_iff prove the two-copy linear matroid
  union formula by exchange. The resulting Cut has deletion count
  plus twice the projected dimension at most twice the original
  dimension. Cut.systematic identifies each fibre with all assignments
  on either of the two disjoint information sets.
* Projection constructs both frequency extensions. Rows, Scalar,
  Wiring and Bases verify the relation code, inverse rank and all
  changes of coordinates. The proof of transfer directly invokes
  PhasePrices.Transfer.canonical_transfer on the resulting data.
* two_bases allows multiple unused bands. total_deficit includes the
  geometric tail estimate for a positive correlation witness and
  a last unused band.

The assignment to levels, the two bases and the input bounds on the
phases are data. Extracting this assignment from a separate comparison
problem and estimating its individual band ranks are outside this library.
-/
