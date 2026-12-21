import RestrictionMoments.PairCost

/-!
# Sharp asymptotic constant from a growing moment and a smaller initial block
-/

namespace RestrictionMoments

noncomputable section
open Filter Real Finset
open scoped Topology

variable {n : ℕ → ℕ} {J E T : ℕ → ℝ} {ρ : ℝ}

theorem log_order (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => log (n i) / (n i : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop.comp hn)

theorem log_budget (hn : Tendsto n atTop atTop) (hr : 0 < ρ)
    (h : Tendsto (fun i => (n i : ℝ) / J i) atTop (𝓝 ρ))
    (a b : ℝ) :
    Tendsto (fun i => (ρ * J i + a + b * log (n i)) / n i) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun i => ρ * J i / n i) atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x := ρ)).mul (h.inv₀ hr.ne')
    simpa [mul_div_assoc, mul_inv_cancel₀ hr.ne'] using he
  have h₂ : Tendsto (fun i => a / (n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h₃ := (tendsto_const_nhds (x := b)).mul (log_order hn)
  simpa [add_div, mul_div_assoc] using (h₁.add h₂).add h₃

theorem threshold_limit (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (n i : ℝ) / J i) atTop (𝓝 ρ))
    (ht : Tendsto (fun i => T i / (n i : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i => threshold (n i) (T i) / J i) atTop (𝓝 ρ) := by
  have h₁ : Tendsto (fun i => log (2 * exp 1 * n i) / (n i : ℝ)) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun i => log (2 * exp 1) / (n i : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have h₃ := h₂.add (log_order hn)
    rw [add_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [← add_div, ← log_mul (by positivity) (by positivity)]
  have hexp := (Real.continuous_exp.tendsto ((1 : ℝ)+0)).comp (ht.add h₁)
  have h₂ := h.mul (hexp.div_const (exp 1))
  rw [add_zero, div_self (exp_pos _).ne', mul_one] at h₂
  apply h₂.congr'
  filter_upwards with i
  simp only [threshold, add_div, Function.comp_apply]
  ring

theorem recursive_bound {d : ℕ → ℕ} {K : ℝ}
    (h : ∀ᶠ i in atTop, d i < i ∧ E i ≤ E (d i) + T i ∧ K * J (d i) + T i ≤ K * J i) :
    ∃ C : ℝ, ∀ i, E i ≤ K * J i + C := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  let C := ∑ j ∈ range m, |E j - K * J j|
  refine ⟨C, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < m
    · have h₀ : |E i - K * J i| ≤ C :=
        single_le_sum (f := fun j => |E j - K * J j|) (fun j _ => abs_nonneg _)
          (mem_range.mpr hi)
      linarith [le_abs_self (E i - K * J i)]
    · obtain ⟨hd, he, ht⟩ := hm i (le_of_not_gt hi)
      linarith [ih (d i) hd]

theorem recursive_sharp {d : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop)
    (hd : Tendsto (fun i => J (d i) / J i) atTop (𝓝 0))
    (ht : Tendsto (fun i => T i / J i) atTop (𝓝 ρ))
    (h : ∀ᶠ i in atTop, d i < i ∧ E i ≤ E (d i) + T i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, E i ≤ (ρ+ε) * J i := by
  let K := ρ + ε/2
  have hm := ((tendsto_const_nhds (x := K)).mul hd).add ht
  rw [mul_zero, zero_add] at hm
  have h₀ : ρ < K := by unfold K; linarith
  have h₁ : ∀ᶠ i in atTop,
      d i < i ∧ E i ≤ E (d i) + T i ∧ K * J (d i) + T i ≤ K * J i := by
    filter_upwards [h, hm.eventually_lt_const h₀,
      hJ.eventually (eventually_gt_atTop 0)] with i hi hle hj
    refine ⟨hi.1, hi.2, (div_le_iff₀ hj).mp ?_⟩
    rw [add_div, mul_div_assoc]
    exact hle.le
  obtain ⟨C, hC⟩ := recursive_bound h₁
  have h₂ : Tendsto (fun i => C / J i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hJ
  filter_upwards [h₂.eventually_lt_const (half_pos he),
    hJ.eventually (eventually_gt_atTop 0)] with i hlt hj
  have hi := hC i
  unfold K at hi
  linarith [(div_lt_iff₀ hj).mp hlt]

end
end RestrictionMoments
