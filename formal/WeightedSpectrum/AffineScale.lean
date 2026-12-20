import WeightedSpectrum.AffineStop

/-! Uniform overshoot bounds for the stopping tree. At the dyadic
resolution 2^t, depth 2t suffices even at the endpoint b = 2a - 1. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Letter Finset
variable (S : System)

theorem factor_bounds (e : Letter) :
    0 < S.factor e ∧ S.factor e ≤ 2/3 ∧ 1 ≤ S.b * S.factor e := by
  have ha := S.a_real
  have hb := S.b_real
  have ha' : (3 : ℝ) ≤ S.a := by
    have hs : 3 ≤ S.a := by have := S.d_two; have := S.d_lt; omega
    exact_mod_cast hs
  have hab : 2 * (S.a : ℝ) ≤ S.b + 1 := by exact_mod_cast S.stable
  cases e with
  | high j =>
    simp only [factor, highRatio]
    refine ⟨by positivity, (div_le_iff₀ hb).mpr (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ hb.ne']
    linarith
  | low i =>
    simp only [factor, lowRatio]
    refine ⟨by positivity, (div_le_iff₀ ha).mpr (by linarith), ?_⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr (by linarith)

theorem stops_scale {n : ℕ} {R : ℝ} (hR : 1 ≤ S.b * R)
    (hN : R * (2/3 : ℝ)^n ≤ 1) {w : Word} (hw : w ∈ S.stops n R) :
    R * S.ratio (highs w) (lows w) ≤ 1 ∧
    1 ≤ (S.b * R) * S.ratio (highs w) (lows w) := by
  induction n generalizing R w with
  | zero =>
    have he : w = [] := by simpa [stops] using hw
    simpa [he, ratio] using And.intro hN hR
  | succ n ih =>
    by_cases hs : R ≤ 1
    · have he : w = [] := by simpa [stops, hs] using hw
      simpa [he, ratio] using And.intro hs hR
    have hpos : 1 < R := lt_of_not_ge hs
    obtain ⟨e, _, v, hv, rfl⟩ := S.stops_decompose hpos hw
    obtain ⟨_, he, hf⟩ := S.factor_bounds e
    have hr : 1 ≤ (S.b : ℝ) * (R * S.factor e) := by
      rw [mul_left_comm]
      exact one_le_mul_of_one_le_of_one_le hpos.le hf
    have hn : R * S.factor e * (2/3 : ℝ)^n ≤ 1 := by
      rw [pow_succ', ← mul_assoc] at hN
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
        (zero_le_one.trans hpos.le)) (by positivity)).trans hN
    simpa only [ratio_cons, mul_assoc] using ih hr hn hv

theorem dyadic_stops (t : ℕ) {w : Word} (hw : w ∈ S.stops (2*t) (2^t)) :
    (2 : ℝ)^t * S.ratio (highs w) (lows w) ≤ 1 ∧
    1 ≤ (S.b * (2 : ℝ)^t) * S.ratio (highs w) (lows w) := by
  have hb : (1 : ℝ) ≤ S.b := by exact_mod_cast S.b_pos
  refine S.stops_scale (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num))) ?_ hw
  rw [pow_mul, ← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

end WeightedSpectrum.Affine.System
