import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! A common correction for losses at the logarithmic height cutoffs. -/
noncomputable section
namespace MixtureCosts

open Real Finset

def kernel (u v : ℝ) := exp (-u * |v|)

theorem kernel_pos (u v : ℝ) : 0 < kernel u v := exp_pos _

theorem kernel_le {u : ℝ} (hu : 0 ≤ u) (v : ℝ) : kernel u v ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (abs_nonneg _))

theorem kernel_shift {u : ℝ} (hu : 0 ≤ u) (v x : ℝ) :
    kernel u v * kernel u x ≤ kernel u (v-x) := by
  unfold kernel
  rw [← exp_add, ← mul_add]
  exact exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (abs_sub v x) (neg_nonpos.mpr hu))

def before (v h : ℝ) := if v ≤ h then (1:ℝ) else 0

theorem after_control {u v h : ℝ} (hu : u ≤ 1) (hh : h < v) :
    exp (h-v) ≤ kernel u (v-h) := by
  unfold kernel
  rw [abs_of_pos (sub_pos.mpr hh)]
  exact exp_le_exp.mpr (by nlinarith)

variable {ι : Type*} [Fintype ι]

def correction (u : ℝ) (w h : ι → ℝ) (v : ℝ) :=
  ∑ i, w i * kernel u (v-h i)

theorem correction_nonneg (u : ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ι → ℝ) (v : ℝ) :
    0 ≤ correction u w h v :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (kernel_pos _ _).le

theorem correction_shift {u : ℝ} (hu : 0 ≤ u) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ι → ℝ) (v x : ℝ) :
    correction u w h v * kernel u x ≤ correction u w h (v-x) := by
  unfold correction
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, sub_right_comm v x]
  exact mul_le_mul_of_nonneg_left (kernel_shift hu _ x) (hw i)

theorem cover {u v : ℝ} (hu : u ≤ 1) {w h a : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∑ i, a i = 1) (bound : ∀ i, a i ≤ w i * exp (h i - v)) :
    1 ≤ ∑ i, a i * (before v (h i) + correction u w h v) := by
  have missed : ∑ i, (a i - a i * before v (h i)) ≤ correction u w h v := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : v ≤ h i
    · simpa [before, hi] using mul_nonneg (hw i) (kernel_pos u (v - h i)).le
    · simpa [before, hi] using
        (bound i).trans (mul_le_mul_of_nonneg_left (after_control hu (lt_of_not_ge hi)) (hw i))
  rw [sum_sub_distrib, ha] at missed
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, ha, one_mul]
  linarith

end MixtureCosts
