import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A bounded-amplitude Fourier estimate implies an L² estimate.
This finite version uses separate source and target subprobabilities. -/
namespace ConditionalPowers
open Finset
variable {ι κ : Type*} [Fintype ι]

noncomputable def applyKernel (p : ι → ℝ) (K : κ → ι → ℂ) (f : ι → ℂ) (j : κ) : ℂ :=
  ∑ i, (p i : ℂ) * K j i * f i

theorem kernel_add (p : ι → ℝ) (K : κ → ι → ℂ) (f g : ι → ℂ) (j : κ) :
    applyKernel p K (f+g) j = applyKernel p K f j + applyKernel p K g j := by
  simp [applyKernel, mul_add, sum_add_distrib]

theorem kernel_l1 (p : ι → ℝ) (K : κ → ι → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ j i, ‖K j i‖ ≤ 1) (g : ι → ℂ) (j : κ) :
    ‖applyKernel p K g j‖ ≤ ∑ i, p i * ‖g i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp i) (hK j i)) (norm_nonneg _)

theorem kernel_l2 [Fintype κ] (p : ι → ℝ) (v : κ → ℝ) (K : κ → ι → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ j, 0 ≤ v j) (h1 : ∑ j, v j ≤ 1)
    (hK : ∀ j i, ‖K j i‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hsmall : ∀ g : ι → ℂ, (∀ i, ‖g i‖ ≤ a⁻¹) →
       ∑ j, v j * ‖applyKernel p K g j‖^2 ≤ a^2)
    (f : ι → ℂ) (hf : ∑ i, p i * ‖f i‖^2 ≤ 1) :
    ∑ j, v j * ‖applyKernel p K f j‖^2 ≤ 4 * a^2 := by
  let g : ι → ℂ := fun i => if ‖f i‖ ≤ a⁻¹ then f i else 0
  let h := f - g
  have hg : ∀ i, ‖g i‖ ≤ a⁻¹ := by
    intro i
    dsimp only [g]
    split_ifs with hh
    · exact hh
    · simp [ha.le]
  have hs : ∑ i, p i * ‖h i‖ ≤ a := by
    calc
      _ ≤ ∑ i, a * (p i * ‖f i‖^2) := by
        refine sum_le_sum fun i _ => ?_
        rw [show h i = f i - g i from rfl]
        dsimp only [g]
        split_ifs with hh
        · rw [sub_self, norm_zero, mul_zero]
          exact mul_nonneg ha.le (mul_nonneg (hp i) (sq_nonneg _))
        · rw [sub_zero]
          have hge : 1 ≤ ‖f i‖ * a := by
            apply (div_le_iff₀ ha).mp
            simpa using (le_of_not_ge hh)
          linarith [mul_le_mul_of_nonneg_left hge (mul_nonneg (hp i) (norm_nonneg (f i)))]
      _ ≤ a := by rw [← mul_sum]; exact mul_le_of_le_one_right ha.le hf
  have hh : ∀ j, ‖applyKernel p K h j‖ ≤ a :=
    fun j => (kernel_l1 p K hp hK h j).trans hs
  calc
    _ ≤ ∑ j, (2*(v j * ‖applyKernel p K g j‖^2) + v j * (2*a^2)) := by
      refine sum_le_sum fun j _ => ?_
      have hb := kernel_add p K g h j
      rw [show g+h=f by dsimp [h]; abel] at hb
      rw [hb]
      have hh' := norm_add_le (applyKernel p K g j) (applyKernel p K h j)
      have hle : ‖applyKernel p K g j + applyKernel p K h j‖^2 ≤
          2 * ‖applyKernel p K g j‖^2 + 2*a^2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hh'.trans (add_le_add_right (hh j) _)) 2).trans ?_
        nlinarith [sq_nonneg (‖applyKernel p K g j‖ - a)]
      linarith [mul_le_mul_of_nonneg_left hle (hv j)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      linarith [hsmall g hg, mul_le_mul_of_nonneg_right h1 (sq_nonneg a)]

end ConditionalPowers
