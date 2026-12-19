import ChainDynamics.Step

/-! Midpoint summation and the monotone cutoff. Rounding the cutoff to
the nearest unit interval retains a correction of at least 17/7 times
the first probability when the shift is at least three. -/

noncomputable section

namespace LinearRate

open Finset

theorem centered_term {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    C / (t + 1/2)^2 ≤ C/t - C/(t+1) := by
  have h : 0 < t+1 := by positivity
  field_simp
  linarith only [hC]

theorem centered_sum {C s : ℝ} {p : ℕ → ℝ}
    (hC : 0 ≤ C) (hs : 1/2 < s) (hp : ∀ n, 0 ≤ p n)
    (hb : ∀ n, p n ≤ C / ((n:ℝ) + s)^2) (n : ℕ) :
    (∑' i, p (i+n)) ≤ C / ((n:ℝ) + s - 1/2) := by
  let b := fun k : ℕ => C / ((k:ℝ) + s - 1/2)
  have hpos (i : ℕ) : 0 < (i:ℝ) + s - 1/2 := by
    linarith only [hs, Nat.cast_nonneg (α := ℝ) i]
  have hh (i : ℕ) : p i ≤ b i - b (i+1) := by
    have ht := centered_term hC (hpos i)
    rw [sub_add_cancel] at ht
    simp only [b, Nat.cast_add, Nat.cast_one]
    rw [show (i:ℝ) + 1 + s - 1/2 = i + s - 1/2 + 1 by ring]
    exact (hb i).trans ht
  apply Real.tsum_le_of_sum_range_le (fun i => hp _)
  intro m
  have he : 0 ≤ b (m+n) := div_nonneg hC (hpos _).le
  calc
    _ ≤ ∑ i ∈ range m, (b (i+n) - b (i+1+n)) := by
      apply sum_le_sum
      intro i _
      rw [show i+1+n = i+n+1 by omega]
      exact hh _
    _ = b n - b (m+n) := by
      have htel (j : ℕ) : (∑ i ∈ range j, (b (i+n) - b (i+1+n))) = b n - b (j+n) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [sum_range_succ, ih]
          ring
      exact htel m
    _ ≤ b n := sub_le_self _ he

theorem rounded_cut {C s p : ℝ} (hC : 0 < C) (hs : 3 ≤ s) (hp : 0 < p)
    (hb : p ≤ C / s^2) :
    ∃ m : ℕ, (m:ℝ)*p + C / ((m:ℝ)+s-1/2) ≤ 2 * Real.sqrt (C*p) - (s-4/7)*p := by
  let t := Real.sqrt (C/p)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t^2 * p = C := by
    rw [show t = Real.sqrt (C/p) from rfl, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  have hs' : 0 < s := by linarith only [hs]
  have hst : s ≤ t := by
    have hh : s^2 ≤ t^2 := by
      apply le_of_mul_le_mul_right _ hp
      rw [he, mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < s^2)).mp hb
    nlinarith only [hh, hs', ht]
  let m := ⌊t-s⌋₊ + 1
  let u := (m:ℝ)+s-1/2
  have hm : (m:ℝ) = (⌊t-s⌋₊:ℝ)+1 := by simp only [m, Nat.cast_add, Nat.cast_one]
  have hu : 7/2 ≤ u := by
    unfold u
    linarith only [hs, hm, Nat.cast_nonneg (α := ℝ) ⌊t-s⌋₊]
  have hu' : 0 < u := by linarith only [hu]
  have hab : -1/2 ≤ u-t ∧ u-t ≤ 1/2 := by
    unfold u
    constructor <;> linarith only [hm, Nat.floor_le (sub_nonneg.mpr hst), Nat.lt_floor_add_one (t-s)]
  have hsquare : (u-t)^2 ≤ u/14 := by
    have h0 : 0 ≤ u-t+1/2 := by linarith only [hab.1]
    have h1 : 0 ≤ 1/2-(u-t) := by linarith only [hab.2]
    linarith only [mul_nonneg h0 h1, hu]
  have hr : Real.sqrt (C*p) = t*p := by
    rw [← he, show t^2 * p * p = (t*p)^2 by ring, Real.sqrt_sq (by positivity : 0 ≤ t*p)]
  refine ⟨m, ?_⟩
  change (m:ℝ)*p + C / u ≤ _
  apply le_of_mul_le_mul_right _ hu'
  rw [add_mul, div_mul_cancel₀ _ hu'.ne', hr, ← he,
    show (m:ℝ) = u-s+1/2 by unfold u; ring]
  linarith only [mul_le_mul_of_nonneg_right hsquare hp.le]

theorem centered_cutoff {C s : ℝ} {p : ℕ → ℝ}
    (hC : 0 < C) (hs : 3 ≤ s) (hp : ∀ n, 0 ≤ p n) (hm : Antitone p)
    (ht : Summable p) (hb : ∀ n, p n ≤ C / ((n:ℝ) + s)^2) :
    (∑' i, p i) ≤ 2 * Real.sqrt (C * p 0) - (s-4/7) * p 0 := by
  rcases (hp 0).eq_or_lt with he | h
  · have hz (i : ℕ) : p i = 0 :=
      le_antisymm ((hm (Nat.zero_le i)).trans_eq he.symm) (hp i)
    simp [hz]
  have h0 : p 0 ≤ C/s^2 := by simpa only [Nat.cast_zero, zero_add] using hb 0
  obtain ⟨m, hcut⟩ := rounded_cut hC hs h h0
  have hpre : (∑ i ∈ range m, p i) ≤ (m:ℝ) * p 0 := by
    refine (sum_le_sum (s := range m) (fun i _ => hm (Nat.zero_le i))).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hend := centered_sum hC.le (by linarith only [hs] : 1/2 < s) hp hb m
  rw [← ht.sum_add_tsum_nat_add m]
  exact (add_le_add hpre hend).trans hcut

end LinearRate
