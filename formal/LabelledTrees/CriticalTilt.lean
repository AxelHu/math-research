import LabelledTrees.Pole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical exponential tilting

The count in the statement has the explicit binomial transition of
the marked path. The result specializes to K n = log (log n).
-/

namespace LabelledTrees

open Filter Topology

private theorem exp_remainder {x : ℝ} (hx' : x ≤ 1 / 2) :
    x ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ x + 2*x^2 := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div] at he
  have hs := (le_div_iff₀ (Real.exp_pos _)).mp he
  have hb : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - x)]
    linarith
  have hh : 1 / (1 - x) ≤ x + 2*x^2 + 1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  linarith

private theorem exp_shift {a θ K : ℝ} (ha : 2 ≤ a) (hθ : 0 < θ)
    (hk : 1 ≤ K) (hk' : θ ≤ K) :
    let u := Real.exp ((1 - θ/K) / a) - 1
    0 ≤ u ∧ u * K ^ 2 ≤ 2 * (K ^ 2 / a) ∧
      θ - 2 * (K ^ 2 / a) ≤ K * (1 - a * u) ∧ K * (1 - a * u) ≤ θ := by
  have hp : 0 < a := by linarith
  have hK : 0 < K := by linarith
  let x := (1 - θ / K) / a
  have h1 := (div_le_one hK).mpr hk'
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h1) hp.le
  have hxa : x * a = 1 - θ / K := div_mul_cancel₀ _ hp.ne'
  have hxa' : x * a ≤ 1 := hxa.trans_le (sub_le_self _ (by positivity))
  have hx' : x ≤ 1 / 2 := by nlinarith
  obtain ⟨hlo, hhi⟩ := exp_remainder hx'
  have hu : Real.exp x - 1 ≤ 2 / a := by
    rw [le_div_iff₀ hp]
    have hx2 : Real.exp x - 1 ≤ 2*x := by nlinarith
    nlinarith
  have he : K * (1 - a * x) = θ := by unfold x; field_simp; ring
  have hx2 : x ^ 2 * a ^ 2 ≤ 1 := by
    rw [← mul_pow]
    simpa using pow_le_pow_left₀ (mul_nonneg hx hp.le) hxa' 2
  have hcost : K * a * (2*x^2) ≤ 2*(K^2 / a) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hx2 hK.le]
  have hlow : θ - 2*(K^2/a) ≤ K * (1 - a * (Real.exp x - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hhi (mul_nonneg hK.le hp.le)]
  have hupp : K * (1 - a * (Real.exp x - 1)) ≤ θ := by
    nlinarith [mul_le_mul_of_nonneg_left hlo (mul_nonneg hK.le hp.le)]
  have hsq := mul_le_mul_of_nonneg_right hu (sq_nonneg K)
  exact ⟨hx.trans hlo, hsq.trans (le_of_eq (by ring)), hlow, hupp⟩

/-- Exponential tilt at a distance θ/K from the pole. -/
theorem critical_tilt {M : ℕ} {θ : ℝ} {K : ℕ → ℝ} (hM : 2 ≤ M)
    (hθ : 0 < θ) (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ others M (1 / M) n
      (fun j ↦ Real.exp ((1 - θ / K n) / (n * varianceHalf M)) ^ (j + 1)) / K n ^ 2)
      atTop (𝓝 (1 / θ ^ 2)) := by
  let a := varianceHalf M
  have ha : 0 < a := varianceHalf_pos hM
  let u (n : ℕ) := Real.exp ((1 - θ / K n) / (n * a)) - 1
  have hs : Tendsto (fun n ↦ 2 * (K n ^ 2 / (n * a))) atTop (𝓝 0) := by
    simpa only [div_div, zero_div, mul_zero] using (hsmall.div_const a).const_mul 2
  have hbounds : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n * K n ^ 2 ≤ 2 * (K n ^ 2 / (n * a)) ∧
      θ - 2 * (K n ^ 2 / (n * a)) ≤ K n * (1 - n * a * u n) ∧
      K n * (1 - n * a * u n) ≤ θ := by
    filter_upwards [hK.eventually (eventually_ge_atTop 1), hK.eventually (eventually_ge_atTop θ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / a))]
      with n hn hn' hna
    exact exp_shift ((div_le_iff₀ ha).mp hna) hθ hn hn'
  have hu := hbounds.mono fun _ h ↦ h.1
  have hsu := squeeze_zero' (hu.mono fun _ h ↦ mul_nonneg h (sq_nonneg _))
    (hbounds.mono fun _ h ↦ h.2.1) hs
  have hgap : Tendsto (fun n ↦ K n * (1 - n * a * u n)) atTop (𝓝 θ) := by
    have ht := hs.const_sub θ
    rw [sub_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
      (hbounds.mono fun _ h ↦ h.2.2.1) (hbounds.mono fun _ h ↦ h.2.2.2)
  simpa only [u, a, add_sub_cancel] using pole_limit hM hθ hK hu hsu hgap

/-- The log-log scale used for the largest recurrent multiplicities. -/
theorem loglog_small :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)^2 / (n : ℝ)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hbig := Real.tendsto_log_atTop.comp hn
  have hs : Tendsto (fun n : ℕ ↦ Real.log n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hn
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ hs
  filter_upwards [hbig.eventually (eventually_ge_atTop 1)] with n h
  have hlog : 1 ≤ Real.log n := h
  have hl := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlog)).trans
    (sub_le_self _ zero_le_one)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hlog) hl 2)
    (Nat.cast_nonneg _)

end LabelledTrees
