import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-! A weighted finite Hölder bound in the normalization of Proposition 6. -/

noncomputable section
namespace ThreeIndicators.Priority
open Finset

variable {p q a b c d : ℝ}

theorem ratio_power (hpq : p.HolderConjugate q) (ha : 0 ≤ a) (hd : 0 < d) :
    (a^q/d)^((q-1)⁻¹) = (a/d^q⁻¹)^p := by
  have h := Real.rpow_nonneg hd.le q⁻¹
  calc
    _ = ((a/d^q⁻¹)^q)^((q-1)⁻¹) := by
      rw [Real.div_rpow ha h,Real.rpow_inv_rpow hd.le hpq.symm.ne_zero]
    _ = _ := by
      rw [← Real.rpow_mul (div_nonneg ha h),← div_eq_mul_inv,← hpq.symm.conjugate_eq]

theorem weight_coefficient (hpq : p.HolderConjugate q) (ha : 0 < a) (c : ℝ) :
    |c/a^q⁻¹|^p = |c|^p/a^(p-1) := by
  rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos ha _),
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg ha.le _),← Real.rpow_mul ha.le,
    inv_mul_eq_div,hpq.div_conj_eq_sub_one]

theorem weight_mass (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 ≤ b) :
    |a^q⁻¹*b|^q = a*b^q := by
  have h := Real.rpow_nonneg ha.le q⁻¹
  rw [abs_of_nonneg (mul_nonneg h hb),Real.mul_rpow h hb,
    Real.rpow_inv_rpow ha.le hpq.symm.ne_zero]

theorem weighted_holder {ι : Type*} (s : Finset ι) (c b P : ι → ℝ)
    (hpq : p.HolderConjugate q) (hp : ∀ i ∈ s, 0 < P i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ha : 0 ≤ a) (hd : 0 < d) (he : a = ∑ i ∈ s, c i * b i)
    (hh : ∑ i ∈ s, P i * (b i)^q ≤ d) :
    (a^q/d)^((q-1)⁻¹) ≤ ∑ i ∈ s, |c i|^p / (P i)^(p-1) := by
  let f := fun i => c i / (P i)^q⁻¹
  let g := fun i => (P i)^q⁻¹ * b i
  have h₁ : ∑ i ∈ s, f i*g i = a := by
    rw [he]
    apply sum_congr rfl
    intro i hi
    dsimp only [f,g]
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hp i hi) _).ne']
  have h₂ : ∑ i ∈ s, |f i|^p = ∑ i ∈ s, |c i|^p / (P i)^(p-1) :=
    sum_congr rfl fun i hi => weight_coefficient hpq (hp i hi) _
  have h₃ : ∑ i ∈ s, |g i|^q ≤ d :=
    le_trans (sum_congr rfl (fun i hi => weight_mass hpq (hp i hi) (hb i hi))).le hh
  have h := Real.inner_le_Lp_mul_Lq s f g hpq
  rw [h₁,one_div,one_div] at h
  have hf : 0 ≤ ∑ i ∈ s, |f i|^p := by positivity
  have hg : 0 ≤ ∑ i ∈ s, |g i|^q := by positivity
  have hk := h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hg h₃ hpq.symm.inv_nonneg) (Real.rpow_nonneg hf p⁻¹))
  have hu := (div_le_iff₀ (Real.rpow_pos_of_pos hd q⁻¹)).mpr hk
  have hv := Real.rpow_le_rpow (div_nonneg ha (Real.rpow_nonneg hd.le _)) hu hpq.nonneg
  rw [Real.rpow_inv_rpow hf hpq.ne_zero,h₂] at hv
  rw [ratio_power hpq ha hd]
  exact hv

end ThreeIndicators.Priority
