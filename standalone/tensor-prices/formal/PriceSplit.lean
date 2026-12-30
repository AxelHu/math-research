module
public import PriceSplit.Cost
public import PriceSplit.Diagonal
public import PriceSplit.Rows

/-!
# Rank estimates from disjoint minors

* `PhasePrices.Split.two_bases_max_gl` produces a largest pair of
  disjoint column bases on a common subset of the prescribed rows.
  The resulting invertible replacement has nonzero multiples of
  distinct coordinate rows there, with total rank change at most 3r.
* `PhasePrices.Split.diagonal_of_rectangles` gives a diagonal
  approximation of rank error at most 3r from a rank bound r on
  every rectangle with disjoint row and column sets.

* `PhasePrices.Split.card_applyRows` counts the possible values of
  a scalar correction on vector-valued letters by its exact rank.

All results hold over an arbitrary field.
-/
