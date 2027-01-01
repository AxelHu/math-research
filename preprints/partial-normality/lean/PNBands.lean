import PNWave

/-! # A finite mixture with off-band leakage -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- Equalize a finite selection according to the available coefficient
budget. A divergent tail allows such a selection arbitrarily late. -/
theorem weights {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ u i) (h1 : 1 ≤ ∑ i ∈ s, u i) :
    ∃ p : ι → ℝ, (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧
      ∀ i ∈ s, p i ≤ u i := by
  have pos : 0 < ∑ i ∈ s, u i := zero_lt_one.trans_le h1
  refine ⟨fun i => u i / ∑ j ∈ s, u j,
    fun i hi => div_nonneg (h i hi) pos.le, ?_, fun i hi => ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← sum_mul,mul_inv_cancel₀ pos.ne']
  · exact div_le_self (h i hi) h1

/-- Only one term is allowed to be large. Outside the frequency bands
one may have a small error, so the densities need not be polynomials. -/
theorem packet {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    {e A B : ℝ} (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ i ∈ s, 0 ≤ p i) (mass : ∑ i ∈ s, p i = 1)
    (norm : ∀ i ∈ s, ‖z i‖ ≤ B)
    (active : ∀ i ∈ s, A < ‖z i‖ → p i ≤ e)
    (apart : ∀ i ∈ s, ∀ j ∈ s, A < ‖z i‖ → A < ‖z j‖ → j = i) :
    ‖∑ i ∈ s, (p i:ℂ)*z i‖ ≤ A + e*B := by
  let bad := s.filter (fun i => A < ‖z i‖)
  have hb : bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact apart j (mem_filter.mp hj).1 i (mem_filter.mp hi).1
      (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hb' : (bad.card:ℝ) ≤ 1 := by exact_mod_cast hb
  have one (i : ι) (hi : i ∈ s) :
      ‖(p i:ℂ)*z i‖ ≤ p i * A + (if A < ‖z i‖ then e*B else 0) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i hi)]
    split
    next h =>
      exact le_add_of_nonneg_of_le (mul_nonneg (hp i hi) hA)
        (mul_le_mul (active i hi h) (norm i hi) (norm_nonneg _) he)
    next h =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hp i hi)
  refine (norm_sum_le _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib,← sum_mul,mass,one_mul,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg he hB) hb') _

end Normality
