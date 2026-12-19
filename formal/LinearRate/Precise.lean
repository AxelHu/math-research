import LinearRate.Centered

/-! A rounded monotone cutoff retaining the precise term from the shift.
For the effective-rank estimate the initial shift can be as small as two. -/

noncomputable section

namespace LinearRate

open Finset

def penalty (s : ℝ) : ℝ := s - 1/2 - 1/(4*s+2)

theorem penalty_floor {s : ℝ} (hs : 2 ≤ s) : 7/5 ≤ penalty s := by
  have h : 1/(4*s+2) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hs])
  unfold penalty
  linarith only [h, hs]

theorem precise_round {C s p : ℝ} (hC : 0 < C) (hs : 2 ≤ s) (hp : 0 < p)
    (hb : p ≤ C / s^2) :
    ∃ m : ℕ, (m:ℝ)*p + C / ((m:ℝ)+s-1/2) ≤ 2 * Real.sqrt (C*p) - penalty s*p := by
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
  have hu : s+1/2 ≤ u := by
    unfold u
    linarith only [hm, Nat.cast_nonneg (α := ℝ) ⌊t-s⌋₊]
  have hu' : 0 < u := by linarith only [hu, hs]
  have hab : -1/2 ≤ u-t ∧ u-t ≤ 1/2 := by
    unfold u
    constructor <;> linarith only [hm, Nat.floor_le (sub_nonneg.mpr hst), Nat.lt_floor_add_one (t-s)]
  have hsquare : (u-t)^2 ≤ 1/(4*s+2)*u := by
    have h0 : 0 ≤ u-t+1/2 := by linarith only [hab.1]
    have h1 : 0 ≤ 1/2-(u-t) := by linarith only [hab.2]
    have hh : (u-t)^2 ≤ 1/4 := by linarith only [mul_nonneg h0 h1]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 4*s+2), hu]
  have hr : Real.sqrt (C*p) = t*p := by
    rw [← he, show t^2 * p * p = (t*p)^2 by ring, Real.sqrt_sq (by positivity : 0 ≤ t*p)]
  refine ⟨m, ?_⟩
  change (m:ℝ)*p + C / u ≤ _
  apply le_of_mul_le_mul_right _ hu'
  rw [add_mul, div_mul_cancel₀ _ hu'.ne', hr, ← he,
    show (m:ℝ) = u-s+1/2 by unfold u; ring]
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_right hsquare hp.le]

theorem precise_cutoff {C s : ℝ} {p : ℕ → ℝ}
    (hC : 0 < C) (hs : 2 ≤ s) (hp : ∀ n, 0 ≤ p n) (hm : Antitone p)
    (ht : Summable p) (hb : ∀ n, p n ≤ C / ((n:ℝ) + s)^2) :
    (∑' i, p i) ≤ 2 * Real.sqrt (C * p 0) - penalty s * p 0 := by
  rcases (hp 0).eq_or_lt with he | h
  · have hz (i : ℕ) : p i = 0 :=
      le_antisymm ((hm (Nat.zero_le i)).trans_eq he.symm) (hp i)
    simp [hz]
  have h0 : p 0 ≤ C/s^2 := by simpa only [Nat.cast_zero, zero_add] using hb 0
  obtain ⟨m, hcut⟩ := precise_round hC hs h h0
  have hpre : (∑ i ∈ range m, p i) ≤ (m:ℝ) * p 0 := by
    refine (sum_le_sum (s := range m) (fun i _ => hm (Nat.zero_le i))).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hend := centered_sum hC.le (by linarith only [hs] : 1/2 < s) hp hb m
  rw [← ht.sum_add_tsum_nat_add m]
  exact (add_le_add hpre hend).trans hcut

end LinearRate
