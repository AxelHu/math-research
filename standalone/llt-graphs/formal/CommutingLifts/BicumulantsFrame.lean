module
public import CommutingLifts.BicumulantsApolar
public import CommutingLifts.BicumulantsSquare

/-!
# Two directions of the comparison, without localization or reconstruction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

/-- The nontrivial input is a nonzero minor over the ground field of the
explicit scalar matrix. It involves neither transitions nor polynomials. -/
structure Frame {B I K : Type*} [Fintype I] [Field K] [Fintype B]
    (T : Filtered B I K) (G R : Type*) [CommRing R] where
  D : Board B G R
  dual : I → Word B G
  basis : I → Word B G
  ne : D.denom ≠ 0
  full : (T.scalar D dual basis).det ≠ 0

namespace Frame
open Equiv Matrix Square
variable {B I K G R : Type*} [Fintype I] [Field K] [Fintype B]
  [CommRing R] [IsDomain R] [Algebra K R] {T : Filtered B I K}
  (F H J : Frame T G R)

def A := T.forward F.D F.basis
def Bwd := T.backward F.D F.dual

def weight (j : I) := (F.basis j).wt

theorem perfect :
    ∃ M : Matrix I I R, F.Bwd * F.A = F.D.denom • M ∧ IsUnit M.det := by
  obtain ⟨M,hm⟩ := Square.factors
    (T.divides_left F.D F.D F.dual F.basis F.D.self_refines)
  refine ⟨M,hm,?_⟩
  rw [T.normalized_det _ _ _ F.ne F.full M hm]
  exact (isUnit_iff_ne_zero.mpr F.full).map (algebraMap K R)

theorem regular : F.A.det ≠ 0 := by
  obtain ⟨M,hm,hu⟩ := F.perfect
  exact (Square.nonzero F.ne hm hu).2

theorem lift (h : F.D.Refines H.D) : ∃ M, F.A * M = H.A := by
  obtain ⟨M,hm,hu⟩ := F.perfect
  exact Square.lift F.ne hm hu (T.divides_left _ _ _ _ h)

theorem back (h : F.D.Refines H.D) {a : R} (ha : H.D.denom = a * F.D.denom) :
    ∃ N, H.A * N = a • F.A := by
  obtain ⟨M,hm,hu⟩ := H.perfect
  apply Square.lift H.ne hm hu
  rw [Matrix.mul_smul]
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,ha]
  exact mul_dvd_mul_left _ (T.divides_right _ _ _ _ h i j)

def change (h : F.D.Refines H.D) := (F.lift H h).choose

theorem comparison (h : F.D.Refines H.D) : F.A * F.change H h = H.A :=
  (F.lift H h).choose_spec

theorem identity : F.change F F.D.self_refines = 1 := by
  apply Square.cancel_matrix F.regular
  rw [comparison,Matrix.mul_one]

theorem compose (h : F.D.Refines H.D) (k : H.D.Refines J.D) (l : F.D.Refines J.D) :
    F.change H h * H.change J k = F.change J l := by
  apply Square.cancel_matrix F.regular
  rw [← Matrix.mul_assoc,comparison,comparison,comparison]

theorem reverse (h : F.D.Refines H.D) {a : R} (ha : H.D.denom = a * F.D.denom) :
    ∃ N, F.change H h * N = a • (1 : Matrix I I R) ∧
      N * F.change H h = a • (1 : Matrix I I R) := by
  obtain ⟨N,hn⟩ := F.back H h ha
  refine ⟨N,Square.cancel_matrix F.regular ?_,Square.cancel_matrix H.regular ?_⟩
  · rw [← Matrix.mul_assoc,comparison,hn,Matrix.mul_smul,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,hn,Matrix.smul_mul,comparison,Matrix.mul_smul,Matrix.mul_one]

end Frame

end Bicumulants

end
end CommutingLifts
