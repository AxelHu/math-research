module
public import CommutingLifts.CollisionsPairs
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The triangular word data imply the determinant and intersection formulas
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

namespace Pairs
open Matrix

variable {R I P : Type*} [CommRing R] [IsDomain R] [Fintype I] [LinearOrder I]
  [Fintype P]

/-- After choosing orientations of the word generators, each pair
contributes a power of its own difference. The empty product is allowed. -/
structure Display (A : Matrix I I R) (B : P → Matrix I I R) where
  difference : P → R
  power : P → I → ℕ
  nonzero : ∀ p, difference p ≠ 0
  apart : ∀ p q, p ≠ q → IsRelPrime (difference p) (difference q)
  global_lower : A.IsLowerTriangular
  pair_lower : ∀ p, (B p).IsLowerTriangular
  global_entry : ∀ i, A i i = ∏ p, difference p ^ power p i
  pair_entry : ∀ p i, B p i i = difference p ^ power p i
  factor : ∀ p, ∃ T, A = B p * T

namespace Display
variable {A : Matrix I I R} {B : P → Matrix I I R} (D : Display A B)

omit [IsDomain R] in
theorem pair_det (p : P) : (B p).det = D.difference p ^ ∑ i, D.power p i := by
  rw [det_of_isLowerTriangular (B p) (D.pair_lower p), ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => D.pair_entry p i

include D in
omit [IsDomain R] in
theorem det_eq : A.det = ∏ p, (B p).det := by
  rw [det_of_isLowerTriangular A D.global_lower]
  simp_rw [D.global_entry]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun p _ => by
    rw [D.pair_det p, Finset.prod_pow_eq_pow_sum]

include D in
theorem full_rank : A.det ≠ 0 := by
  rw [D.det_eq]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => by
    rw [D.pair_det p]
    exact pow_ne_zero _ (D.nonzero p)

include D in
theorem intersection [DecompositionMonoid R] (x : I → R) :
    Contains A x ↔ ∀ p, Contains (B p) x := by
  apply reconstruct A B D.full_rank D.factor (dvd_of_eq D.det_eq) _ x
  intro p q hpq
  rw [D.pair_det, D.pair_det]
  exact (D.apart p q hpq).pow

end Display
end Pairs

end Collisions

end
end CommutingLifts
