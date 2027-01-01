import Recovery.Integrability

/-! # Recovery as the exponent increases to one -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Scale

lemma log_limit : Tendsto (fun τ : ℝ ↦ τ * log τ) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_inv_nhdsGT_zero).neg
  simpa only [Function.comp_apply,pow_one,one_mul,mul_one,add_zero,log_inv,div_inv_eq_mul,
    neg_mul,mul_neg,neg_neg,neg_zero,mul_comm] using ht

lemma slack_limit : Tendsto slack (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := h.sub (log_limit.const_mul 3)
  simp only [mul_zero,sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun τ ↦ by rw [slack,mul_assoc])

lemma approach : Tendsto (fun q : ℝ ↦ 1-q) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h₁ : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub h₁
    simpa only [sub_self] using h
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact sub_pos.mpr (show q < 1 from hq)

end Scale

section PowerLimit

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}

lemma rate_limit (C D V : ℝ) : Tendsto (rate C D V) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := ((h.mul_const V).add (slack_limit.mul_const (1 + 2*C))).add (h.const_mul (big D))
  have ht := ((h.mul_const (debit C V)).add (ha.const_mul 3)).add h
  simp only [mul_zero,zero_mul,zero_add] at ht
  exact ht

include g

theorem tau_limit (hf : Test K f) :
    Tendsto (fun τ : ℝ ↦ τ * value ν f (result G τ)) (𝓝[>] 0) (𝓝 (mean μ f)) := by
  obtain ⟨C,a⟩ := fits g
  obtain ⟨D,s⟩ := second g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (rate_limit C D (ν.real K))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by exact zero_lt_one))] with τ ht hu
  rw [Real.norm_eq_abs]
  exact power_error g a s ht hu hf

omit g [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [BorelSpace X] [MeasurableSpace X]
    [MetricSpace X] in
lemma result_eq (G : ℕ → X → ℝ≥0∞) (q : ℝ) :
    result G (1 - q) = fun x ↦ profile G x ^ q := by
  funext x
  rw [result, sub_sub_cancel]

theorem power_real (hf : Test K f) :
    Tendsto (fun q : ℝ ↦ (1-q) * value ν f (fun x ↦ profile G x ^ q))
      (𝓝[<] 1) (𝓝 (mean μ f)) := by
  simpa only [Function.comp_def,result_eq] using (tau_limit g hf).comp approach

theorem powers {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    Integrable (fun x ↦ profile G x ^ q) ν := by
  have ht := result_int g (sub_pos.mpr h1) (sub_lt_self 1 hq)
  simpa only [result_eq] using ht

end PowerLimit

end Recovery
end
