module
public import CommutingLifts.BicumulantsBoard

/-!
# Integral changes of coordinates via a scaled perfect pairing
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Square

open Matrix
variable {I J R : Type*} [CommRing R] [IsDomain R] [Fintype I]
  {a : R} {A B M : Matrix I I R}

def Divides (t : R) (C : Matrix I J R) : Prop := ∀ i j, t ∣ C i j

omit [IsDomain R] [Fintype I] in
theorem factors {C : Matrix I J R} (h : Divides a C) : ∃ H, C = a • H := by
  choose f hf using h
  exact ⟨.of f,Matrix.ext fun i j => hf i j⟩

omit [Fintype I] in
theorem cancel_scalar (ha : a ≠ 0) {P Q : Matrix I J R} (h : a • P = a • Q) :
    P = Q := by
  ext i j
  exact mul_left_cancel₀ ha (congrArg (fun Z : Matrix I J R => Z i j) h)

theorem cancel_matrix (h : A.det ≠ 0) {P Q : Matrix I J R} (he : A * P = A * Q) :
    P = Q := by
  have hh := congrArg (A.adjugate * ·) he
  simp only [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at hh
  exact cancel_scalar h hh

theorem cancel_vector (h : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro x y he
  have hh := congrArg (A.adjugate *ᵥ ·) he
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at hh
  exact funext fun i => mul_left_cancel₀ h (congrFun hh i)

theorem nonzero (ha : a ≠ 0) (hb : B * A = a • M) (hu : IsUnit M.det) :
    B.det ≠ 0 ∧ A.det ≠ 0 := by
  have hg := congrArg Matrix.det hb
  rw [det_mul,det_smul] at hg
  exact mul_ne_zero_iff.mp (hg.symm ▸ mul_ne_zero (pow_ne_zero _ ha) hu.ne_zero)

theorem lift (ha : a ≠ 0) (hb : B * A = a • M) (hu : IsUnit M.det)
    {P : Matrix I J R} (hp : Divides a (B * P)) :
    ∃ H, A * H = P := by
  obtain ⟨C,hc⟩ := factors hp
  refine ⟨M⁻¹ * C,cancel_matrix (nonzero ha hb hu).1 ?_⟩
  rw [← Matrix.mul_assoc,hb,Matrix.smul_mul,← Matrix.mul_assoc,M.mul_nonsing_inv hu,
    Matrix.one_mul,hc]

end Square

end Bicumulants

end
end CommutingLifts
