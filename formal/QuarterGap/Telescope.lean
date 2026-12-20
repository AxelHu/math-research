import QuarterGap.Law

/-! From estimates on successive windows to a bound with a single
overhead. Neither disjoint distributions nor independence between
windows is needed for this telescoping step. -/

noncomputable section

namespace QuarterGap

open Finset

theorem telescope (n : ℕ) (H Y cost err : ℕ → ℝ) (k f : ℝ)
    (h : ∀ i < n, k*f + (1-f)*(H (i+1)-H i) - err i ≤ Y (i+1)-Y i - cost i) :
    n*k*f + (1-f)*(H n-H 0) - ∑ i ∈ range n, err i ≤
      Y n-Y 0 - ∑ i ∈ range n, cost i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith [h n (Nat.lt_succ_self n)]

/-- The assumptions separate the finite entropy estimates from the
limiting argument. The separation constant C is held fixed. -/
structure Trial (F c x z C ε : ℝ) where
  n : ℕ
  H : ℕ → ℝ
  Y : ℕ → ℝ
  cost : ℕ → ℝ
  err : ℕ → ℝ
  k : ℝ
  f : ℝ
  T : ℝ
  time : 0 < T
  duration : 0 ≤ n * k
  bounded : n * k ≤ C * T
  below : f ≤ F
  near : F ≤ f + ε
  hidden : (x-1-ε) * T ≤ H n - H 0
  initial : (1-ε) * T ≤ Y 0
  overhead : ∑ i ∈ range n, err i ≤ ε * T
  step : ∀ i < n, k*f + (1-f)*(H (i+1)-H i) - err i ≤ Y (i+1)-Y i - cost i
  total : Y n - ∑ i ∈ range n, cost i ≤ (T+n*k) * F + c*z*T + ε*T

theorem Trial.lower {F c x z C ε : ℝ} (h : Trial F c x z C ε)
    (hx : 1 ≤ x) (hf : 0 ≤ F) (hu : F ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) :
    x ≤ x * F + c*z + (5+C)*ε := by
  have ht := telescope h.n h.H h.Y h.cost h.err h.k h.f h.step
  have hl : 0 ≤ 1-h.f := by linarith [h.below]
  have h₂ : 1-h.f ≤ 2 := by linarith [h.near]
  have ha := mul_le_mul_of_nonneg_left h.hidden hl
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_nonneg.mpr h.below) (sub_nonneg.mpr hx)) h.time.le
  have hc := mul_le_mul_of_nonneg_right h₂ (mul_nonneg he.le h.time.le)
  have hd := mul_le_mul_of_nonneg_left h.near h.duration
  have he₀ := mul_le_mul_of_nonneg_right h.bounded he.le
  apply le_of_mul_le_mul_right _ h.time
  linarith [h.overhead,h.initial,h.total]

theorem high_rate {F c x z C : ℝ} (hx : 1 < x) (hf : 0 ≤ F) (hu : F ≤ 1)
    (hC : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Nonempty (Trial F c x z C ε)) :
    1-c*z/x ≤ F := by
  have hx₀ := zero_lt_one.trans hx
  rw [sub_le_comm,le_div_iff₀ hx₀]
  by_contra! hbad
  have hδ : 0 < x - x*F - c*z := by linarith
  have hc : 0 < 5+C := by linarith
  let ε := min 1 ((x-x*F-c*z) / (2 * (5+C)))
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he₁ : ε ≤ 1 := min_le_left _ _
  have he₂ : ε * (2 * (5+C)) ≤ x-x*F-c*z :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨t⟩ := h ε he he₁
  linarith [t.lower hx.le hf hu he he₁]

end QuarterGap
