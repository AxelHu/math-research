module

public import PriceMixed.Triangular

/-!
# Mixed final tests on products of phases

This package checks the finite calculations in lists.tex from the
right side of (mixed-test) through the two additional Cauchy--Schwarz
steps, the charge for nonquadratic pivots and the quadratic interaction
bounds. Declarations are in the namespace PhasePrices.Mixed.

* Theorems mixed_cs and mixed_product give the full row bound and
  the independent product over selected rows. The matrices are first
  represented by additive equivalences between spaces of slots.
* Theorem moment_eq_one_iff characterizes the equality case by third
  differences at all base points. Theorems charge_family and finite_gap
  sum deficits across a fixed family and extract a uniform positive
  cost on a finite label set. Theorem pivot_bound takes scalar minors
  directly and yields the integer cutoff for all disjoint pivots.
* Theorems cross_rank and matrix_bound give the squared-modulus bound
  against a bicharacter by translation orthogonality and rank-nullity.
  Theorem standard_character supplies the prime-field character.
* Theorems output_translate and entries_charge isolate arbitrary scalar
  entries of the tested polar forms by averaging translated slices.
  Theorem triangular_charge bounds the cost of clearing the detected
  rows in the lower-left block. Theorem rectangle_bound bounds every
  disjoint rectangle of the tested scalar matrix for quadratic outputs.

External inputs are the original mixed-test lower bound, the detection
of the relevant labels by the tests, and the scalar invertibility data.
The quadratic applications take circle-valued polynomial representatives
with the stated polarization identity. The package does not construct
the test family, carry out the preceding gluings, or derive equivalence
of phase products. The two scalar minor hypotheses of pivot_bound are
the outputs of PhasePrices.Split.Minor.mulVec_bijective. The block
replacement and diagonal approximation are independent matrix results.
-/
