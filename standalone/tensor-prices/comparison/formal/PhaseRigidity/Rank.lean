module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Rank distance for the propagation arguments
-/

namespace PhaseRigidity

open Matrix Module

variable {I F : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {X Y Z : Matrix I I F} {d e : ℕ}

omit [DecidableEq I] in
theorem rank_add (X Y : Matrix I I F) : (X + Y).rank ≤ X.rank + Y.rank := by
  have h : LinearMap.range (X+Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨X *ᵥ v,⟨v,rfl⟩, Y *ᵥ v,⟨v,rfl⟩,(Matrix.add_mulVec _ _ _).symm⟩
  simp only [← Matrix.finrank_range_mulVecLin]
  apply (Submodule.finrank_mono h).trans
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  exact (Nat.le_add_right _ _).trans_eq he

theorem rank_zero_iff (X : Matrix I I F) : X.rank = 0 ↔ X = 0 := by
  refine ⟨fun hx => ?_,fun h => by rw [h,Matrix.rank_zero]⟩
  rw [← Matrix.finrank_range_mulVecLin] at hx
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hx
  ext i j
  have h : X *ᵥ Pi.single j 1 = 0 :=
    DFunLike.congr_fun hx (Pi.single j 1)
  rw [mulVec_single_one] at h
  exact congrFun h i

theorem unit_scaled {c : F} (hc : c ≠ 0) (hx : IsUnit X) : IsUnit (c • X) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hc) ((Matrix.isUnit_iff_isUnit_det X).mp hx).ne_zero

/-- Rank of the difference is at most d. -/
def Near (X Y : Matrix I I F) (d : ℕ) : Prop := (X-Y).rank ≤ d

omit [DecidableEq I] [Fintype I] in
theorem Near.refl (X : Matrix I I F) (d : ℕ) : Near X X d := by
  rw [Near,sub_self,Matrix.rank_zero]
  exact Nat.zero_le _

theorem near_zero : Near X Y 0 ↔ X = Y := by
  rw [Near,Nat.le_zero,rank_zero_iff,sub_eq_zero]

omit [DecidableEq I] in
theorem Near.trans (h : Near X Y d) (k : Near Y Z e) : Near X Z (d+e) := by
  unfold Near
  rw [← sub_add_sub_cancel X Y Z]
  exact (rank_add _ _).trans (Nat.add_le_add h k)

theorem Near.scale (h : Near X Y d) (c : F) : Near (c • X) (c • Y) d := by
  rw [Near,← smul_sub]
  have he : c • (X-Y) = (c • (1 : Matrix I I F)) * (X-Y) := by
    rw [Matrix.smul_mul,Matrix.one_mul]
  rw [he]
  exact (rank_mul_le_right _ _).trans h

theorem Near.symm (h : Near X Y d) : Near Y X d := by
  simpa only [neg_one_smul,Near,neg_sub_neg] using h.scale (-1)

theorem Near.cancel_left (hz : IsUnit Z) (h : Near (Z * X) (Z * Y) d) :
    Near X Y d := by
  rw [Near,← Matrix.mul_sub,rank_mul_eq_right_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp hz)] at h
  exact h

theorem Near.cancel_scale {c : F} (hc : c ≠ 0) (h : Near (c • X) (c • Y) d) :
    Near X Y d := by
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h.scale c⁻¹

theorem Near.rigid {a b : F} (hx : IsUnit X) (h : Near (a • X) (b • X) d)
    (hd : d < Fintype.card I) : a = b := by
  by_contra hn
  rw [Near,← sub_smul,rank_of_isUnit _ (unit_scaled (sub_ne_zero.mpr hn) hx)] at h
  exact hd.not_ge h

end PhaseRigidity
