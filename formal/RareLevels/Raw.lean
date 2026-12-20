import RareLevels.Value
import RareLevels.Send

/-! The full two-region bound for arbitrary finite raw row data. No
auxiliary assignment inequalities or directional identities are inputs.
Both rare weights and heights are positive. Either rare column may be
unused, and the entire first column may vanish. -/

noncomputable section
namespace RareLevels.Two.Rows
open Finset

variable {I : Type*} [Fintype I] {R : Rows I} {p q α γ : ℝ}

theorem free_only (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) (hz : R.axis = 0) :
    R.value p α γ = firstFree p q α γ (R.parameter p α γ) R.free := by
  have h₀ : ∑ i, (R.f i + R.g i + R.both i) ≤ 0 := by
    unfold axis at hz
    linarith only [hz,h.axis]
  have h₁ (i : I) (_ : i ∈ univ) : 0 ≤ R.f i + R.g i + R.both i :=
    add_nonneg (add_nonneg (f_nonneg h i) (g_nonneg h i)) (both_nonneg h i)
  rw [objective_identity hpq h hα hγ,total,hz,zero_add]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  have h₂ := (single_le_sum h₁ (mem_univ i)).trans h₀
  have hf : R.f i = 0 := by linarith only [h₂,f_nonneg h i,g_nonneg h i,both_nonneg h i]
  have hg : R.g i = 0 := by linarith only [h₂,f_nonneg h i,g_nonneg h i,both_nonneg h i]
  have hm : R.both i = 0 := by linarith only [h₂,f_nonneg h i,g_nonneg h i,both_nonneg h i]
  simp [levelGain,gain,hf,hg,hm]

theorem free_bound (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) (hs : R.safe q) :
    firstFree p q α γ (R.parameter p α γ) R.free ≤
      ∑ c, norm p (direction p q α γ (R.parameter p α γ) c) := by
  have hd (c : Bool) : ∑ j, R.free c j ^ q ≤ 1-R.axis^q := by
    have h₁ := (raw_feasible h hs c (fun _ => {none})).2
    simp only [sum_singleton,ratio,size,zero_mul,sum_const_zero,sub_zero] at h₁
    linarith only [h₁]
  have hτ := Set.Ioo_subset_Icc_self (parameter_open p h hα hγ)
  have h₁ := direction_nonneg hpq hα hγ hτ
  apply le_trans (dots_bound hpq (free_nonneg h) h₁ hd)
  have h₂ : 0 ≤ 1-R.axis^q :=
    sub_nonneg.mpr (axis_cost hpq.symm.lt (raw_feasible h hs))
  have h₃ := Real.rpow_le_rpow h₂ (sub_le_self _ (Real.rpow_nonneg (axis_nonneg h) q))
    (one_div_nonneg.mpr hpq.symm.pos.le)
  rw [Real.one_rpow] at h₃
  exact mul_le_of_le_one_left (sum_nonneg fun c _ => norm_nonneg p (h₁ c)) h₃

theorem raw_bound (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) (hs : R.safe q) :
    (R.value p α γ)^p ≤ (quota p q α γ (Fintype.card I))^p +
      (∑ c, norm p (direction p q α γ (R.parameter p α γ) c))^p := by
  have hτ := Set.Ioo_subset_Icc_self (parameter_open p h hα hγ)
  rcases (axis_nonneg h).eq_or_lt with hA|hA
  · have h₀ : 0 ≤ quota p q α γ (Fintype.card I) := by
      have h₁ := sub_nonneg.mpr ((div_le_one hpq.symm.pos).mpr hpq.symm.lt.le)
      have h₂ := hpq.symm.pos
      unfold quota
      positivity
    have h₁ := direction_nonneg hpq hα hγ hτ
    have h₂ : 0 ≤ firstFree p q α γ (R.parameter p α γ) R.free :=
      sum_nonneg fun c _ => sum_nonneg fun j _ => mul_nonneg (free_nonneg h c j) (h₁ c j)
    rw [free_only hpq h hα hγ hA.symm]
    exact (Real.rpow_le_rpow h₂ (free_bound hpq h hα hγ hs) hpq.pos.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg h₀ _))
  rw [objective_identity hpq h hα hγ]
  exact paired_bound hpq hA hα hγ hτ (fun i => div_pos (h.height i) h.left)
    (fun i => div_pos (h.height i) h.right) (f_nonneg h) (g_nonneg h) (both_nonneg h)
    (free_nonneg h) (ratios_compatible p α γ h) (raw_feasible h hs)

end RareLevels.Two.Rows
