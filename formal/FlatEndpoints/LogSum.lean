import Mathlib

/-! Logarithmic weights at positive integer samples, with explicit errors. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

private theorem log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rw [← log_div hy.ne' hx.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h

theorem log_product_lower (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n) :
    S.card * log S.card - S.card ≤ ∑ n ∈ S, log (n : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h ↦ lt_irrefl a (ha _ h)
    have hs : ∀ n ∈ S, 0 < n := fun n h ↦ hp n (Finset.mem_insert_of_mem h)
    have hsub : insert a S ⊆ Finset.Icc 1 a := by
      intro n h
      refine Finset.mem_Icc.mpr ⟨hp n h, ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact le_rfl
      exact (ha _ h).le
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Finset.card_insert_of_notMem hn] at hcard
    have hle : (S.card : ℝ) + 1 ≤ a := by
      exact_mod_cast show S.card + 1 ≤ a by omega
    have hlog := log_le_log (by positivity) hle
    have hstep : (S.card : ℝ) * (log (S.card + 1 : ℝ) - log S.card) ≤ 1 := by
      by_cases h : S.card = 0
      · simp [h]
      have hk : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      simpa using log_increment hk (show 0 < (S.card : ℝ) + 1 by positivity)
    rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih hs, hstep, hlog]

theorem log_product_upper {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, log (n : ℝ) ≤ (N + 1 : ℝ) * log N - N + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hp : 0 < (k : ℝ) := by exact_mod_cast hk
    have hstep := log_increment (show 0 < (k : ℝ) + 1 by positivity) hp
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hstep]

theorem log_samples (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n) {R : ℝ} (hR : 0 < R) :
    ∑ n ∈ S, log (R / n) ≤ S.card * log R - ∑ n ∈ S, log (n : ℝ) := by
  have h : ∑ n ∈ S, log (R / n) = ∑ n ∈ S, (log R - log (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ log_div hR.ne' ?_
    exact (Nat.cast_pos.mpr (hp n hn)).ne'
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

theorem log_budget (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n)
    {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∑ n ∈ S, log (R / n) ≤ c * R + S.card * log (1 / c) := by
  by_cases h : S.card = 0
  · have hS := Finset.card_eq_zero.mp h
    simpa [hS] using (mul_pos hc hR).le
  have hk : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hstep := log_increment hk (mul_pos hc hR)
  rw [log_mul hc.ne' hR.ne'] at hstep
  rw [log_div one_ne_zero hc.ne', log_one]
  nlinarith only [log_product_lower S hp, hstep, log_samples S hp hR]

theorem log_total {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) - 1 - log N ≤ ∑ n ∈ Finset.Icc 1 N, log ((N : ℝ) / n) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have h : ∑ n ∈ Finset.Icc 1 N, log ((N : ℝ) / n) =
      ∑ n ∈ Finset.Icc 1 N, (log N - log (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ log_div hp.ne' ?_
    exact (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1).ne'
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  linarith only [log_product_upper hN]

end FlatEndpoints
