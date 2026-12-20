import AnalyticOverlaps.GuardPartial

/-! For one fixed random word, a successor determines its predecessor.
Retain only successors carrying more than half of the mass in their
fiber. The discarded mass is charged to the entropy of that fiber. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test
open scoped Classical

variable {X Y : Type*} [DecidableEq X] [Fintype Y]

def splitCost (p : Y → X) (w : Y → ℝ) (y : Y) :=
  w y * log (aggregate p w (p y)) - L (w y)

lemma splitCost_nonneg (p : Y → X) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (y : Y) :
    0 ≤ splitCost p w y := by
  unfold splitCost L
  rcases (hw y).eq_or_lt with h|h
  · simp [← h]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (log_le_log h (le_aggregate p hw y)) h.le)

lemma minority (p : Y → X) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (y : Y) (h : 2*w y ≤ aggregate p w (p y)) :
    w y ≤ 2 * splitCost p w y := by
  unfold splitCost L
  rcases (hw y).eq_or_lt with e|e
  · simp [← e]
  have hlog := log_le_log (show 0 < 2*w y by positivity) h
  rw [log_mul (by norm_num) e.ne'] at hlog
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at this
    linarith
  linarith [mul_le_mul_of_nonneg_left (show 1/2 + log (w y) ≤
    log (aggregate p w (p y)) by linarith) e.le]

def majority (p : Y → X) (w : Y → ℝ) : Set Y :=
  {y | aggregate p w (p y) < 2*w y}

lemma major_injective (p : Y → X) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    Set.InjOn p (majority p w) := by
  classical
  intro y hy z hz h
  by_contra hn
  have hsub : ({y,z} : Finset Y) ⊆ univ.filter (fun i => p i = p y) := by
    intro i hi
    rcases mem_insert.mp hi with hi|hi
    · simp [hi]
    · simp [mem_singleton.mp hi, h]
  have he : w y + w z ≤ aggregate p w (p y) := by
    have hl := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun i _ _ => hw i)
    simpa only [sum_pair hn] using hl
  change aggregate p w (p y) < 2*w y at hy
  change aggregate p w (p z) < 2*w z at hz
  rw [h] at he hy
  linarith

variable [Nonempty Y]

def branch (p : Y → X) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) : PartialEquiv Y X :=
  (major_injective p hw).toPartialEquiv p _

lemma branch_apply (p : Y → X) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (y : Y) :
    branch p w hw y = p y := rfl

lemma branch_positive (p : Y → X) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    {y : Y} (hy : y ∈ (branch p w hw).source) : 0 < w y := by
  change aggregate p w (p y) < 2*w y at hy
  linarith [aggregate_nonneg p hw (p y)]

lemma branch_error (p : Y → X) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (a : Y → ℝ) (b : X → ℝ) (q : ℝ) (y : Y) :
    q * (a y - share (branch p w hw) a b y) ≤
        |w y - q*a y| + 2 * splitCost p w y +
        if y ∈ (branch p w hw).source then
          |aggregate p w (p y) - q*b (p y)| else 0 := by
  have hp := splitCost_nonneg p hw y
  have he := neg_le_abs (w y - q*a y)
  by_cases hy : y ∈ (branch p w hw).source
  · rw [if_pos hy, share, if_pos hy, branch_apply]
    rcases le_total (a y) (b (p y)) with h|h
    · rw [min_eq_left h, sub_self, mul_zero]
      positivity
    rw [min_eq_right h]
    linarith [le_abs_self (aggregate p w (p y) - q*b (p y)), le_aggregate p hw y]
  rw [if_neg hy, share, if_neg hy]
  change ¬aggregate p w (p y) < 2*w y at hy
  linarith [minority p hw y (le_of_not_gt hy)]

variable [Fintype X]

omit [Nonempty Y] in
lemma splitCost_sum (p : Y → X) (w : Y → ℝ) :
    ∑ y, splitCost p w y = (∑ x, L (aggregate p w x)) - ∑ y, L (w y) := by
  unfold splitCost L
  rw [sum_sub_distrib, aggregate_mul p w (fun x => log (aggregate p w x))]

lemma branch_loss (p : Y → X) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (a : Y → ℝ) (b : X → ℝ) (q : ℝ) :
    q * loss (branch p w hw) a b ≤
        (∑ y, |w y - q*a y|) + 2 * (∑ y, splitCost p w y) +
        ∑ x, |aggregate p w x - q*b x| := by
  have he := sum_le_sum (s := univ) fun y _ => branch_error p hw a b q y
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← sum_filter] at he
  refine he.trans (add_le_add le_rfl ?_)
  exact sum_source_le (branch p w hw) (b := fun x => |aggregate p w x - q*b x|)
    (fun _ => abs_nonneg _)

end AnalyticOverlaps.Guard
