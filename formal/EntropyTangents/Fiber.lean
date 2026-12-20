import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite entropy estimate used to discard the weak Fourier part.
Weights may already include a grid probability and a cutoff. -/

noncomputable section

namespace EntropyTangents

open Finset

def information (w : ℝ) : ℝ := w * Real.log w - w + 1

theorem hellinger {w : ℝ} (hw : 0 ≤ w) :
    (Real.sqrt w - 1)^2 ≤ information w := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    simp [information]
  · have hs := Real.sqrt_pos_of_pos hw
    have hg := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt hw.le] at hg
    have he : w * (Real.sqrt w)⁻¹ = Real.sqrt w := by
      calc
        w * (Real.sqrt w)⁻¹ =
            Real.sqrt w * Real.sqrt w * (Real.sqrt w)⁻¹ := by
              rw [Real.mul_self_sqrt hw.le]
        _ = Real.sqrt w := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    have hg' := mul_le_mul_of_nonneg_left hg hw.le
    rw [mul_sub, he] at hg'
    unfold information
    nlinarith [Real.sq_sqrt hw.le]

theorem info_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ information w :=
  (sq_nonneg _).trans (hellinger hw)

theorem deviation {w : ℝ} (hw : 0 ≤ w) :
    |w - 1| ≤ 2 * Real.sqrt (information w) + information w := by
  have hl := hellinger hw
  have ha : |Real.sqrt w - 1| ≤ Real.sqrt (information w) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hl
  have id : w - 1 = 2 * (Real.sqrt w - 1) + (Real.sqrt w - 1)^2 := by
    nlinarith [Real.sq_sqrt hw]
  calc
    |w - 1| = |2 * (Real.sqrt w - 1) + (Real.sqrt w - 1)^2| := congrArg abs id
    _ ≤ |2 * (Real.sqrt w - 1)| + |(Real.sqrt w - 1)^2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg (sq_nonneg (Real.sqrt w - 1))]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num)) hl

/-- A weighted finite KL bound. The coefficient of the last term is
the actual size bound of the test function on the selected fibers. -/
theorem weak_bound {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (f : ι → ℂ)
    {M : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, ((a i * (w i - 1) : ℝ) : ℂ) * f i‖ ≤
      2 * (Real.sqrt (∑ i ∈ s, a i * information (w i)) *
        Real.sqrt (∑ i ∈ s, a i * ‖f i‖ ^ 2)) +
      M * ∑ i ∈ s, a i * information (w i) := by
  let u (i : ι) := Real.sqrt (a i * information (w i))
  let v (i : ι) := Real.sqrt (a i) * ‖f i‖
  have hu : ∀ i ∈ s, u i ^ 2 = a i * information (w i) :=
    fun i hi => Real.sq_sqrt (mul_nonneg (ha i hi) (info_nonneg (hw i hi)))
  have hv : ∀ i ∈ s, v i ^ 2 = a i * ‖f i‖^2 := by
    intro i hi
    unfold v
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt s u v
  rw [sum_congr rfl hu, sum_congr rfl hv] at hc
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (2 * (u i * v i) + M * (a i * information (w i))) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i hi)]
      have h₁ := mul_le_mul_of_nonneg_left (deviation (hw i hi)) (ha i hi)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (f i))
      have h₃ := mul_le_mul_of_nonneg_right (hf i hi)
        (mul_nonneg (ha i hi) (info_nonneg (hw i hi)))
      unfold u v
      rw [Real.sqrt_mul (ha i hi)]
      have he : Real.sqrt (a i) * Real.sqrt (information (w i)) *
          (Real.sqrt (a i) * ‖f i‖) = a i * Real.sqrt (information (w i)) * ‖f i‖ := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (ha i hi)]
        ring
      rw [he]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) le_rfl

end EntropyTangents
