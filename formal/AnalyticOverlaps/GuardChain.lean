import AnalyticOverlaps.GuardLayer

/-! The finite probability estimate for a succession of random and
prescribed steps. Only the entropy of the terminal label is discarded.
The history itself need not be trivial on the event. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
variable {w₀ : Ω → ℝ} {E : Ω → Prop} {X Y : Cut Ω}

inductive Layer (w₀ : Ω → ℝ) (E : Ω → Prop) (X Y : Cut Ω)
    (active : Prop) (δ : ℝ) : Prop where
  | mk {U : Type} [Fintype U] [DecidableEq U] (T : Transition w₀ E X Y U)
      (geometry : active → T.Obstructed δ)

theorem Layer.lower {active : Prop} [Decidable active] {δ : ℝ}
    (h : Layer w₀ E X Y active δ) (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hp : 0 < probability w₀ E) :
    (if active then δ else 0) ≤
      potential (condition w₀ E) w₀ Y - potential (condition w₀ E) w₀ X := by
  obtain ⟨T,hT⟩ := h
  split
  · exact T.increment hw₀ ht hp (hT ‹active›)
  · exact (stepCost_nonneg T.pred (joint_nonneg (condition_nonneg hw₀ hp)
      T.symbol Y.label) T.pos).trans (T.step_le hw₀ ht hp)

omit [Nonempty Ω] in
theorem potential_start (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E)
    (p : Ω) (hx : ∀ i, X.past i = p) :
    potential (condition w₀ E) w₀ X = 0 := by
  have he : X.past = fun _ => p := funext hx
  have h : ∀ i, condition w₀ E i ≠ 0 → X.label i = X.classify p := by
    intro i _
    exact congrArg X.classify (hx i)
  rw [potential, entropy_of_constant (condition_total hp) _ h,
    he, history_const (condition_total hp) ht, mul_zero, add_zero]

omit [Nonempty Ω] in
theorem potential_end (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hp : 0 < probability w₀ E) (p : Ω) (hy : ∀ i, E i → Y.label i = p) :
    potential (condition w₀ E) w₀ Y ≤ -2 * log (probability w₀ E) := by
  rw [potential, entropy_of_constant (condition_total hp) p
    (fun i hi => hy i (condition_mem hi))]
  linarith [history_event Y.past hw₀ ht hp]

/-- The active times may be arbitrary and the step alphabets may vary.
The exponent is the sum of the individual lower bounds divided by two.
There is no conditional-probability hypothesis at any of the steps. -/
theorem guard_return_sum {k : ℕ} {M : Finset ℕ} {δ : ℕ → ℝ} (C : ℕ → Cut Ω)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p)
    (hend : ∃ p, ∀ i, E i → (C k).label i = p)
    (hM : M ⊆ range k)
    (hl : ∀ j < k, Layer w₀ E (C j) (C (j+1)) (j ∈ M) (δ j)) :
    probability w₀ E ≤ exp (-(∑ j ∈ M, δ j) / 2) := by
  rcases le_or_gt (probability w₀ E) 0 with h | hp
  · exact h.trans (exp_pos _).le
  obtain ⟨p,hp'⟩ := hstart
  obtain ⟨q,hq⟩ := hend
  let A : ℕ → ℝ := fun j => potential (condition w₀ E) w₀ (C j)
  have ha : A 0 = 0 := potential_start ht hp p hp'
  have hb : A k ≤ -2 * log (probability w₀ E) := potential_end hw₀ ht hp q hq
  have hf : (range k).filter (· ∈ M) = M := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨hM hj,hj⟩⟩
  have hs : (∑ j ∈ range k, if j ∈ M then δ j else 0) ≤
      ∑ j ∈ range k, (A (j+1) - A j) :=
    sum_le_sum fun j hj => (hl j (mem_range.mp hj)).lower hw₀ ht hp
  rw [← sum_filter, hf, sum_range_sub, ha] at hs
  rw [← Real.log_le_iff_le_exp hp]
  linarith

theorem guard_return {k : ℕ} {M : Finset ℕ} {δ : ℝ} (C : ℕ → Cut Ω)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p)
    (hend : ∃ p, ∀ i, E i → (C k).label i = p)
    (hM : M ⊆ range k)
    (hl : ∀ j < k, Layer w₀ E (C j) (C (j+1)) (j ∈ M) δ) :
    probability w₀ E ≤ exp (-(M.card * δ) / 2) := by
  simpa only [sum_const, nsmul_eq_mul] using
    guard_return_sum (δ := fun _ => δ) C hw₀ ht hstart hend hM hl

end AnalyticOverlaps.Guard
