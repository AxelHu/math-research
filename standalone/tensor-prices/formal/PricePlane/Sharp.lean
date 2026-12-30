module

public import PricePlane.Holes

/-!
# Exact squared norm of the chosen exterior gate

The optimization is over input vectors for this middle map. It makes
no claim of optimality over other possible control protocols.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Fintype Real
variable {B : Type*} [LinearOrder B] [Fintype B] {d : ℕ} (e : Fin d × Fin d ≃ B)

theorem holes_eigen (r : Fin d) : Eigen e (2*(d : ℝ)-1) (holes e r) := by
  funext j
  have h := gram e (holes e r) j
  rw [Finset.sum_congr rfl (fun k _ => lift_holes e r k j),
    Finset.sum_sub_distrib,Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,card_fin] at h
  rw [Pi.smul_apply,eq_sub_of_add_eq h]
  push_cast
  rw [sub_smul,mul_smul,one_smul,two_smul,Nat.cast_smul_eq_nsmul]
  abel

theorem on_eigenvector {μ : ℝ} {v : Fin d → Space B} (h : Eigen e μ v) :
    ∑ i, ‖middle e v i‖^2 = μ * ∑ i, ‖v i‖^2 := by
  have he := congrArg Complex.re (inner_back e v (middle e v))
  unfold Eigen at h
  rw [h,Complex.re_sum,Complex.re_sum] at he
  simp only [Pi.smul_apply,inner_smul_right,Complex.re_ofReal_mul] at he
  simpa only [← RCLike.re_to_complex,inner_self_eq_norm_sq,Finset.mul_sum] using he

theorem attained (hd : 0 < d) :
    ∃ v : Fin d → Space B, 0 < ∑ j, ‖v j‖^2 ∧
      ∑ i, ‖middle e v i‖^2 = (2*(d : ℝ)-1)*∑ j, ‖v j‖^2 := by
  let r := (⟨0,hd⟩ : Fin d)
  refine ⟨holes e r,?_,on_eigenvector e (holes_eigen e r)⟩
  exact (pow_pos (norm_pos_iff.mpr (holes_ne e r r)) 2).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖holes e r j‖) (Finset.mem_univ r))

theorem sharp (hd : 0 < d) :
    IsLeast {C : ℝ | ∀ v : Fin d → Space B,
      ∑ i, ‖middle e v i‖^2 ≤ C*∑ j, ‖v j‖^2} (2*(d : ℝ)-1) := by
  refine ⟨improved e,?_⟩
  intro C hC
  obtain ⟨v,hv,he⟩ := attained e hd
  exact le_of_mul_le_mul_right (he.symm.le.trans (hC v)) hv

end PhasePrices.Plane.Gate
