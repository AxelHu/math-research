import LabelledTrees.Window

/-!
# Critical moderate deviations

For every positive threshold a, the logarithm of the probability
that the tagged population exceeds a n σ² K / 2 is asymptotic to -aK.
Here K tends to infinity and K²/n tends to zero. In particular the
exponent on the iterated-logarithm scale is sharp.
-/

namespace LabelledTrees

open Filter Topology Set

noncomputable section

def tailProbability (M n : ℕ) (K a : ℝ) :=
  others M (1 / M) n (fun j ↦ if a < scaledCount M n K j then 1 else 0)

theorem window_le_tail {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (K a b : ℝ) :
    windowProbability M n K a b ≤ tailProbability M n K a := by
  apply others_mono hM
  intro j
  by_cases h : a < scaledCount M n K j
  · rw [if_pos h]
    split <;> norm_num
  · simp [mem_Ioo, h]

private theorem critical_markov {M n : ℕ} {K : ℝ} (hM : 2 ≤ M)
    (hk : 1 ≤ K) (a : ℝ) :
    Real.exp ((K-1)*a) * tailProbability M n K a ≤ tiltedMean M n K 1 * K ^ 2 := by
  have hp : 0 < K := by linarith
  unfold tiltedMean tailProbability
  rw [div_mul_cancel₀ _ (by positivity : K ^ 2 ≠ 0), ← others_mul]
  apply others_mono hM
  intro j
  rw [Polynomial.eval_one, mul_one]
  split
  next ht =>
    rw [mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le (sub_nonneg.mpr hk))
  next => exact (mul_zero _).trans_le (Real.exp_pos _).le

theorem critical_tail_upper {M : ℕ} {K : ℕ → ℝ} (hM : 2 ≤ M)
    (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) (a : ℝ) :
    ∀ᶠ n in atTop, tailProbability M n (K n) a ≤
      (2 * Real.exp a) * K n ^ 2 * Real.exp (-(K n * a)) := by
  have ht := polynomial_tilt hM hK hsmall 1
  have h1 : squareMean 1 < 2 := by norm_num [squareMean, sectionMean]
  filter_upwards [hK.eventually (eventually_ge_atTop 1), ht.eventually_lt_const h1] with n hk hh
  have he := (critical_markov (n := n) hM hk a).trans
    (mul_le_mul_of_nonneg_right hh.le (sq_nonneg _))
  have h := (le_div_iff₀' (Real.exp_pos _)).mpr he
  apply h.trans
  rw [div_eq_mul_inv, ← Real.exp_neg, show -((K n - 1) * a) = a + -(K n * a) by ring,
    Real.exp_add]
  exact le_of_eq (by ring)

theorem critical_tail_lower {M : ℕ} {K : ℕ → ℝ} {a b : ℝ} (hM : 2 ≤ M)
    (ha : 0 < a) (hab : a < b) (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * K n ^ 2 * Real.exp (-(K n * b)) ≤
      tailProbability M n (K n) a := by
  obtain ⟨c, hc, hl⟩ := critical_window hM ha hab hK hsmall
  exact ⟨c, hc, hl.mono fun n hn ↦ hn.trans (window_le_tail hM n (K n) a b)⟩

private theorem envelope_limit {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Tendsto (fun n ↦ Real.log (c * K n ^ 2 * Real.exp (-(K n * b))) / K n)
      atTop (𝓝 (-b)) := by
  have hlog : Tendsto (fun n ↦ Real.log (K n) / K n) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hK
  have hh := ((hK.const_div_atTop (Real.log c)).add (hlog.const_mul 2)).sub_const b
  rw [mul_zero, add_zero, zero_sub] at hh
  apply hh.congr'
  filter_upwards [hK.eventually (eventually_gt_atTop 0)] with n hk
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_exp, Real.log_pow]
  push_cast
  field_simp
  ring

theorem critical_tail_rate {M : ℕ} {K : ℕ → ℝ} {a : ℝ} (hM : 2 ≤ M) (ha : 0 < a)
    (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (tailProbability M n (K n) a) / K n)
      atTop (𝓝 (-a)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let b := (a-x) / 2
    have hb : a < b := by unfold b; linarith
    obtain ⟨c, hc, hl⟩ := critical_tail_lower hM ha hb hK hsmall
    filter_upwards [hl, hK.eventually (eventually_gt_atTop 0),
      (envelope_limit hK hc b).eventually_const_lt (show x < -b by unfold b; linarith)]
      with n hn hk he
    exact he.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hn) hk.le)
  · intro x hx
    obtain ⟨c, hc, hl⟩ := critical_tail_lower hM ha (lt_add_one a) hK hsmall
    have he := envelope_limit hK (show 0 < 2 * Real.exp a by positivity) a
    filter_upwards [hl, critical_tail_upper hM hK hsmall a,
      hK.eventually (eventually_gt_atTop 0), he.eventually_lt_const hx] with n hn hu hk ht
    apply lt_of_le_of_lt _ ht
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (lt_of_lt_of_le (by positivity) hn) hu) hk.le

/-- The lower estimate used by the disjoint restarts, with any two
strictly separated positive constants and no asymptotic assumption. -/
theorem loglog_tail {M : ℕ} {a b : ℝ} (hM : 2 ≤ M) (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / Real.log n ^ b ≤
      others M (1 / M) n (fun j ↦ if a * (n * varianceHalf M * Real.log (Real.log n)) <
        ((j : ℝ) + 1) then 1 else 0) := by
  let K := fun n : ℕ ↦ Real.log (Real.log n)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := Real.tendsto_log_atTop.comp hn
  have hk : Tendsto K atTop atTop := Real.tendsto_log_atTop.comp ht
  obtain ⟨c, hc, h⟩ := critical_tail_lower hM ha hab hk loglog_small
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, hk.eventually (eventually_ge_atTop 1), ht.eventually
    (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hi hp hl hn'
  have hl' : 0 < Real.log n := hl
  have hv := varianceHalf_pos hM
  have hp' : 0 < K n := zero_lt_one.trans_le hp
  have hden : 0 < n * varianceHalf M * K n := by positivity
  rw [Real.rpow_def_of_pos hl', div_eq_mul_inv, ← Real.exp_neg]
  apply le_trans _ (hi.trans _)
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (one_le_pow₀ hp))
      (Real.exp_pos _).le
  · exact le_of_eq (by simp only [tailProbability, scaledCount, lt_div_iff₀ hden, K])

end

end LabelledTrees
