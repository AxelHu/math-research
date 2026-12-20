import AnalyticOverlaps.GuardBranch

/-! Explicit cost for one random word. The two variations and the
discarded part of the inverse fibers are paid for simultaneously. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- A row lists the joint masses of one fixed word with the successor
labels. Marginals a and b are respectively after and before the step. -/
def rowCost (p : Y → X) (w : Y → ℝ) (q : ℝ) (a : Y → ℝ) (b : X → ℝ) :=
  penalty w (fun y => q * a y) +
  penalty (aggregate p w) (fun x => q * b x) +
  ∑ y, splitCost p w y

lemma scale_support {I : Type*} {x a : I → ℝ} {q : ℝ}
    (hq : 0 < q) (hs : ∀ i, a i = 0 → x i = 0) :
    ∀ i, q * a i = 0 → x i = 0 :=
  fun i hi => hs i ((mul_eq_zero.mp hi).resolve_left hq.ne')

lemma rowCost_nonneg (p : Y → X) {w : Y → ℝ} {q : ℝ} {a : Y → ℝ} {b : X → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hq : 0 < q) (ha : ∀ y, 0 ≤ a y) (hb : ∀ x, 0 ≤ b x)
    (hwa : ∀ y, a y = 0 → w y = 0)
    (hwb : ∀ x, b x = 0 → aggregate p w x = 0) :
    0 ≤ rowCost p w q a b :=
  add_nonneg (add_nonneg
    (penalty_nonneg hw (fun y => mul_nonneg hq.le (ha y)) (scale_support hq hwa))
    (penalty_nonneg (aggregate_nonneg p hw) (fun x => mul_nonneg hq.le (hb x))
      (scale_support hq hwb)))
    (sum_nonneg fun y _ => splitCost_nonneg p hw y)

theorem row_loss [Nonempty Y] (p : Y → X) {w : Y → ℝ} {q r : ℝ}
    {a : Y → ℝ} {b : X → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hq : 0 < q) (ha : ∀ y, 0 ≤ a y) (hb : ∀ x, 0 ≤ b x)
    (hwa : ∀ y, a y = 0 → w y = 0)
    (hwb : ∀ x, b x = 0 → aggregate p w x = 0)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r*q * loss (branch p w hw) a b ≤ rowCost p w q a b + 4*r^2*(∑ y, w y) := by
  have h1 := variation_sum hw (fun y => mul_nonneg hq.le (ha y))
    (scale_support hq hwa) hr hr'
  have h2 := variation_sum (aggregate_nonneg p hw)
    (fun x => mul_nonneg hq.le (hb x)) (scale_support hq hwb) hr hr'
  rw [aggregate_total] at h2
  have hs : 0 ≤ ∑ y, splitCost p w y := sum_nonneg fun y _ => splitCost_nonneg p hw y
  have hl := mul_le_mul_of_nonneg_left (branch_loss p hw a b q) hr
  unfold rowCost
  linarith [mul_le_mul_of_nonneg_right hr' hs]

omit [DecidableEq X] in
lemma penalty_scale {w a : X → ℝ} {q : ℝ} (hq : 0 < q)
    (hs : ∀ x, a x = 0 → w x = 0) :
    penalty w (fun x => q*a x) =
    (∑ x, L (w x)) - (∑ x, w x) * log q -
      (∑ x, w x * log (a x)) - (∑ x, w x) + q*(∑ x, a x) := by
  rw [sum_mul, mul_sum]
  simp only [penalty, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : a x = 0
  · simp [cost, hs x h]
  simp only [cost, log_mul hq.ne' h]
  ring

/-- Recover the signed entropy increment from nonnegative local costs. -/
lemma rowCost_eq (p : Y → X) {w : Y → ℝ} {q : ℝ} {a : Y → ℝ} {b : X → ℝ}
    (hq : 0 < q) (hab : ∑ y, a y = ∑ x, b x)
    (hwa : ∀ y, a y = 0 → w y = 0)
    (hwb : ∀ x, b x = 0 → aggregate p w x = 0) :
    rowCost p w q a b =
      2 * penalty (aggregate p w) (fun x => q * b x) +
      (∑ x, aggregate p w x * log (b x)) - ∑ y, w y * log (a y) := by
  unfold rowCost
  rw [splitCost_sum, penalty_scale hq hwa, penalty_scale hq hwb, aggregate_total, hab]
  ring

end AnalyticOverlaps.Guard
