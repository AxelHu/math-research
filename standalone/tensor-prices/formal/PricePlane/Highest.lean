module

public import PricePlane.Weight

/-!
# The sharp upper bound for the squared norm

On the last nonzero component j of a highest vector, each strictly
earlier component contributes precisely minus that component to the
Gram correction. The diagonal contribution is positive semidefinite.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Fintype
variable {B : Type*} [LinearOrder B] [Fintype B] {d : ℕ} (e : Fin d × Fin d ≃ B)

theorem last_equation {μ : ℝ} {v : Fin d → Space B} (hv : Eigen e μ v)
    (kill : ∀ a b, a < b → shift e a b v = 0) (j : Fin d)
    (hj : ∀ k, j < k → v k = 0) :
    (μ : ℂ) • v j + (j.val • (-v j) + act (lift e j j) (v j)) = d • v j := by
  have hk (k : Fin d) :
      act (lift e k j) (v k) =
        (if k < j then -v j else 0) + if k = j then act (lift e j j) (v j) else 0 := by
    rcases lt_trichotomy k j with h|rfl|h
    · have ht := congrFun (kill k j h) k
      simp only [shift,Pi.zero_apply] at ht
      simp [h,h.ne,eq_neg_of_add_eq_zero_left ht]
    · simp
    · simp [hj k h,not_lt.mpr h.le,h.ne']
  have he := gram e v j
  have hs : Finset.univ.filter (fun k => k < j) = Finset.Iio j := by ext; simp
  rw [hv,Pi.smul_apply,Finset.sum_congr rfl (fun k _ => hk k),Finset.sum_add_distrib,
    Fintype.sum_ite_eq' j (fun _ => act (lift e j j) (v j)),← Finset.sum_filter,
    hs,Finset.sum_const,Fin.card_Iio,card_fin] at he
  exact he

theorem eigen_bound {μ : ℝ} {v : Fin d → Space B} (hv : Eigen e μ v) (h₀ : v ≠ 0) :
    μ ≤ 2*(d : ℝ)-1 := by
  classical
  obtain ⟨w,hw,hw₀,kill⟩ := highest e hv h₀
  let S := Finset.univ.filter (fun j => w j ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw₀
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := S.max' hs
  have hj : w j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hl (k) (h : j < k) : w k = 0 := by
    by_contra hne
    exact h.not_ge (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
  have he := last_equation e hw kill j hl
  rw [← Nat.cast_smul_eq_nsmul ℂ j.val,← Nat.cast_smul_eq_nsmul ℂ d] at he
  have h := congrArg (fun y => (inner ℂ (w j) y).re) he
  have hn : (inner ℂ (w j) (w j)).re = ‖w j‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [inner_add_right,inner_smul_right,inner_neg_right,Complex.add_re,
    Complex.mul_re,Complex.neg_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,hn,zero_mul,sub_zero] at h
  have hp : 0 < ‖w j‖^2 := pow_pos (norm_pos_iff.mpr hj) _
  have hu : (j.val : ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  apply le_of_mul_le_mul_right _ hp
  linarith [diagonal_pos e j (w j),mul_le_mul_of_nonneg_right hu hp.le]

end PhasePrices.Plane.Gate
