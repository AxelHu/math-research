import EntropyTangents.Fiber
import EntropyTangents.Characters

/-! A difference from the uniform mean has squared norm at most four
times the relative entropy. This is used on the q choices of the next
digit, conditional on a suffix. -/

noncomputable section

namespace EntropyTangents

open Finset

theorem drift {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (f : ι → ℂ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha₁ : ∑ i ∈ s, a i = 1) (hw₁ : ∑ i ∈ s, a i * w i = 1)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hz : ∑ i ∈ s, (a i : ℂ) * f i = 0) :
    ‖∑ i ∈ s, ((a i * w i : ℝ) : ℂ) * f i‖ ^ 2 ≤
      4 * ∑ i ∈ s, a i * information (w i) := by
  let u (i : ι) := Real.sqrt (a i) * |Real.sqrt (w i) - 1|
  let v (i : ι) := Real.sqrt (a i) * (Real.sqrt (w i) + 1)
  have hu : (∑ i ∈ s, u i ^ 2) ≤ ∑ i ∈ s, a i * information (w i) := by
    refine sum_le_sum fun i hi => ?_
    unfold u
    rw [mul_pow, Real.sq_sqrt (ha i hi), sq_abs]
    exact mul_le_mul_of_nonneg_left (hellinger (hw i hi)) (ha i hi)
  have hv : (∑ i ∈ s, v i ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ s, 2 * (a i * w i + a i) := by
        refine sum_le_sum fun i hi => ?_
        unfold v
        rw [mul_pow, Real.sq_sqrt (ha i hi)]
        have he : (Real.sqrt (w i)+1)^2 ≤ 2 * (w i + 1) := by
          nlinarith [sq_nonneg (Real.sqrt (w i) - 1), Real.sq_sqrt (hw i hi)]
        linarith [mul_le_mul_of_nonneg_left he (ha i hi)]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hw₁, ha₁]; norm_num
  have hh : ‖∑ i ∈ s, ((a i * w i : ℝ) : ℂ) * f i‖ ≤ ∑ i ∈ s, u i * v i := by
    rw [← sub_zero (∑ i ∈ s, ((a i * w i : ℝ) : ℂ) * f i), ← hz, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (hf i hi)) ?_
    unfold u v
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (ha i hi)]
    have hfac : a i * w i - a i =
        a i * ((Real.sqrt (w i) - 1) * (Real.sqrt (w i) + 1)) := by
      rw [mul_comm (Real.sqrt (w i) - 1) _, ← sq_sub_sq, Real.sq_sqrt (hw i hi)]
      ring
    rw [hfac, abs_mul, abs_of_nonneg (ha i hi), abs_mul,
      abs_of_nonneg (show 0 ≤ Real.sqrt (w i) + 1 by positivity)]
  have hcs := sum_mul_sq_le_sq_mul_sq s u v
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (hcs.trans ?_)
  rw [mul_comm 4]
  exact mul_le_mul hu hv (by positivity) ((by positivity : 0 ≤ ∑ i ∈ s, u i ^ 2).trans hu)

/-- The information cost is exactly the entropy deficit for a uniform
reference distribution written in density coordinates. -/
theorem drift_digits {q : ℕ} (hq : 0 < q) (π : ℕ → ℝ) (z : ℕ → ℂ)
    (hπ : ∀ i ∈ range q, 0 ≤ π i) (h₁ : ∑ i ∈ range q, π i = 1)
    (hz : ∑ i ∈ range q, z i = 0) (hu : ∀ i ∈ range q, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ range q, (π i : ℂ) * z i‖ ^ 2 ≤
      4 * (Real.log q + ∑ i ∈ range q, π i * Real.log (π i)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hu₀ : ∑ _i ∈ range q, (q:ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hq'.ne']
  have hw (i : ℕ) : (q:ℝ)⁻¹ * (q * π i) = π i := inv_mul_cancel_left₀ hq'.ne' (π i)
  have hzero : ∑ i ∈ range q, (((q:ℝ)⁻¹ : ℝ) : ℂ) * z i = 0 := by
    rw [← mul_sum, hz, mul_zero]
  have hd := drift (range q) (fun _ => (q:ℝ)⁻¹) (fun i => q * π i) z
    (fun _ _ => (inv_pos.mpr hq').le) (fun i hi => mul_nonneg hq'.le (hπ i hi))
    hu₀ (by simp only [hw]; exact h₁) hu hzero
  simp only [hw] at hd
  have hid (i : ℕ) : (q:ℝ)⁻¹ * information (q * π i) =
      π i * Real.log q + π i * Real.log (π i) - π i + (q:ℝ)⁻¹ := by
    by_cases he : π i = 0
    · simp [he, information]
    unfold information
    rw [Real.log_mul hq'.ne' he, mul_add, mul_sub, ← mul_assoc, hw]
    ring
  simp only [hid] at hd
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    h₁, hu₀, one_mul, sub_add_cancel] at hd
  exact hd

end EntropyTangents
