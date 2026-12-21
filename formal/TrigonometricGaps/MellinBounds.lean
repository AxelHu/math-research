import TrigonometricGaps.MellinRoots
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
The same triangle inequality bounds each normalized factor at both ends
of the real line. The factor exp(u) is only needed at the right end.
-/

noncomputable section
open Real Set MeasureTheory

namespace TrigonometricGaps.Mellin

variable {B : Finset ℝ}

private theorem root_bounds (u s : ℝ) :
    ‖1 - root s‖ ≤ 2 * ‖(exp u : ℂ) - root s‖ ∧
    exp u * ‖1 - root s‖ ≤ 2 * ‖(exp u : ℂ) - root s‖ := by
  have he : ‖(exp u : ℂ)‖ = exp u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hl := abs_norm_sub_norm_le (exp u : ℂ) (root s)
  rw [he, root_norm] at hl
  have h : ‖(exp u : ℂ) - 1‖ ≤ ‖(exp u : ℂ) - root s‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hl
  constructor
  · have h' := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (exp u) (root s)
    rw [norm_sub_rev 1 (exp u : ℂ)] at h'
    linarith
  · have h' := norm_sub_le_norm_sub_add_norm_sub (exp u : ℂ) (root s)
      ((exp u : ℂ) * root s)
    rw [show root s - (exp u : ℂ) * root s = (1 - (exp u : ℂ)) * root s by ring,
      norm_mul, root_norm, mul_one, norm_sub_rev 1,
      show (exp u : ℂ) - (exp u : ℂ) * root s = (exp u : ℂ) * (1 - root s) by ring,
      norm_mul, he] at h'
    linarith

theorem Symmetric.ratio_le (hB : Symmetric B) (u : ℝ) :
    ratio B u ≤ 2 ^ B.card ∧ exp (B.card*u) * ratio B u ≤ 2 ^ B.card := by
  have hn : ratio B u = ‖den B 0‖ / ‖den B u‖ := by
    rw [← norm_div, ← hB.ratio_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hB.ratio_pos u)]
  have hd := norm_pos_iff.mpr (hB.den_ne u)
  rw [hn, ← mul_div_assoc, div_le_iff₀ hd, div_le_iff₀ hd]
  unfold den
  simp only [exp_zero, Complex.ofReal_one, norm_prod, exp_nat_mul]
  constructor
  · simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
      Finset.prod_le_prod (s := B) (fun s _ => norm_nonneg (1 - root s))
        (fun s _ => (root_bounds u s).1)
  · simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
      Finset.prod_le_prod (s := B)
        (fun s _ => mul_nonneg (exp_pos u).le (norm_nonneg (1 - root s)))
        (fun s _ => (root_bounds u s).2)

theorem Symmetric.integrable (hB : Symmetric B) {w : ℝ} (hw : 0 < w) (hm : w < B.card) :
    Integrable (fun u => ratio B u * exp (w*u)) := by
  have hc : Continuous (fun u => ratio B u * exp (w*u)) :=
    hB.ratio_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · refine Integrable.mono' ((integrableOn_exp_mul_Iic hw 0).integrable.const_mul
      ((2 : ℝ)^B.card)) hc.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hB.ratio_pos u) (exp_pos _))]
    exact mul_le_mul_of_nonneg_right (hB.ratio_le u).1 (exp_pos _).le
  · refine Integrable.mono' ((integrableOn_exp_mul_Ioi (sub_neg.mpr hm) 0).integrable.const_mul
      ((2 : ℝ)^B.card)) hc.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hB.ratio_pos u) (exp_pos _)),
      show w*u = B.card*u + (w-B.card)*u by ring, Real.exp_add]
    rw [← mul_assoc, mul_comm (ratio B u)]
    exact mul_le_mul_of_nonneg_right (hB.ratio_le u).2 (exp_pos _).le

end TrigonometricGaps.Mellin
