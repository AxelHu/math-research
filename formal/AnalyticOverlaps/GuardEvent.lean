import AnalyticOverlaps.GuardHistory

/-! A finite sample after conditioning. No lower bound on the event
probability is needed. The terminal charge is exactly its surprise. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test
open scoped Classical

variable {Ω P : Type*} [Fintype Ω]

def probability (w₀ : Ω → ℝ) (E : Ω → Prop) :=
  ∑ i ∈ univ.filter E, w₀ i

def condition (w₀ : Ω → ℝ) (E : Ω → Prop) (i : Ω) :=
  if E i then w₀ i / probability w₀ E else 0

lemma condition_total {w₀ : Ω → ℝ} {E : Ω → Prop}
    (hp : 0 < probability w₀ E) :
    ∑ i, condition w₀ E i = 1 := by
  unfold condition
  rw [← sum_filter]
  simp_rw [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

lemma condition_nonneg {w₀ : Ω → ℝ} {E : Ω → Prop}
    (hw : ∀ i, 0 ≤ w₀ i) (hp : 0 < probability w₀ E) (i : Ω) :
    0 ≤ condition w₀ E i := by
  unfold condition
  split
  · exact div_nonneg (hw i) hp.le
  · exact le_rfl

lemma condition_support (w₀ : Ω → ℝ) (E : Ω → Prop) (i : Ω)
    (h : w₀ i = 0) : condition w₀ E i = 0 := by simp [condition,h]

lemma condition_mem {w₀ : Ω → ℝ} {E : Ω → Prop} {i : Ω}
    (h : condition w₀ E i ≠ 0) : E i := by
  by_contra he
  simp [condition,he] at h

theorem penalty_condition {w₀ : Ω → ℝ} {E : Ω → Prop}
    (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E) :
    penalty (condition w₀ E) w₀ = -log (probability w₀ E) := by
  have he (i : Ω) : cost (condition w₀ E i) (w₀ i) =
      condition w₀ E i * (-log (probability w₀ E) - 1) + w₀ i := by
    by_cases hi : w₀ i = 0
    · rw [condition_support w₀ E i hi,cost_zero,zero_mul,zero_add]
    by_cases h : E i
    · rw [condition, if_pos h, cost, L, log_div hi hp.ne']
      ring
    · simp [condition, h, cost_zero]
  unfold penalty
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, condition_total hp, ht]
  ring

lemma penalty_same (w : Ω → ℝ) : penalty w w = 0 := by
  apply sum_eq_zero
  intro i _
  simp only [cost,L]
  ring

variable [Fintype P] [DecidableEq P]

omit [Fintype P] in
lemma constant_law (p : P) {w : Ω → ℝ} (ht : ∑ i, w i = 1) (j : P) :
    aggregate (fun _ => p) w j = if p = j then 1 else 0 := by
  by_cases h : p = j <;> simp [aggregate,h,ht]

lemma entropy_of_constant {f : Ω → P} {w : Ω → ℝ} (ht : ∑ i, w i = 1)
    (p : P) (hf : ∀ i, w i ≠ 0 → f i = p) :
    entropy (aggregate f w) = 0 := by
  rw [aggregate_congr f (fun _ => p) w hf]
  unfold entropy
  suffices h : (∑ x, L (aggregate (fun _ => p) w x)) = 0 by rw [h,neg_zero]
  apply sum_eq_zero
  intro j _
  rw [constant_law p ht]
  split <;> simp [L]

lemma history_const {w w₀ : Ω → ℝ} (h : ∑ i, w i = 1) (h₀ : ∑ i, w₀ i = 1)
    (p : P) :
    history w w₀ (fun _ => p) = 0 := by
  unfold history
  have he : aggregate (fun _ => p) w = aggregate (fun _ => p) w₀ :=
    funext fun x => (constant_law p h x).trans (constant_law p h₀ x).symm
  rw [he,penalty_same]

theorem history_event (H : Ω → P) {w₀ : Ω → ℝ} {E : Ω → Prop}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E) :
    history (condition w₀ E) w₀ H ≤ -log (probability w₀ E) :=
  (penalty_aggregate H (condition_nonneg hw₀ hp) hw₀ (condition_support w₀ E)).trans_eq
    (penalty_condition ht hp)

end AnalyticOverlaps.Guard
