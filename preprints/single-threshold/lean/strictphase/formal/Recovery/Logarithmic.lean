import Recovery.Truncate

/-! # Logarithmic recovery on positive tests -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Rough

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)

include g a

lemma upper (hf : Test K f) {t : ℝ} (ht : 0 ≤ t) :
    value ν f (capped G t) - t * mean μ f ≤ C + 1 + ν.real K := by
  obtain ⟨hm,hm'⟩ := high_bounds ht
  have he : exp (t - high t) ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr hm)
  have hh := cap_high g hf t (high t)
  have hs := (abs_le.mp (a.2 (high t) (Nat.succ_pos _) f hf)).2
  have hm₀ := mean_bounds g hf
  linarith only [hh,hs,mul_le_mul_of_nonneg_right he (show 0 ≤ ν.real K from measureReal_nonneg),
    mul_le_mul_of_nonneg_right hm' hm₀.1,hm₀.2]

include s in
lemma lower (hf : Test K f) {t : ℝ} (ht : 0 ≤ t) :
    t * mean μ f - value ν f (capped G t) ≤ C + D * (4 * exp 1) + 2 * log (t+2) := by
  have hi := cap_low g s hf t (low t)
  have hs := (abs_le.mp (a.2 (low t) (Nat.succ_pos _) f hf)).1
  have hm₀ := mean_bounds g hf
  have hw : (t - (low t:ℝ)) * mean μ f ≤ 2 * log (t+2) * 1 :=
    mul_le_mul (low_near _) hm₀.2 hm₀.1
      (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
  linarith only [hi,hs,hw,mul_le_mul_of_nonneg_left (low_penalty ht) s.1]

include s in
theorem rough (hf : Test K f) {t : ℝ} (ht : 0 ≤ t) :
    |value ν f (capped G t) - t * mean μ f| ≤
      (C + 1 + ν.real K + D * (4 * exp 1)) + 2 * log (t+2) := by
  have hd := mul_nonneg s.1 (show 0 ≤ 4 * exp 1 by positivity)
  have he := log_nonneg (by linarith : 1 ≤ t+2)
  have hk : 0 ≤ ν.real K := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith only [lower g a s hf ht,hk],
    by linarith only [upper g a hf ht,hd,he]⟩

end Rough

section CapLimit

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}

lemma error_limit (C : ℝ) :
    Tendsto (fun t : ℝ ↦ (C + 2 * log (t+2)) / t) atTop (𝓝 0) := by
  have hl := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have ht : Tendsto (fun t : ℝ ↦ log (t+2) / t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hl
  have hh := (tendsto_id.const_div_atTop C).add (ht.const_mul 2)
  simpa only [mul_zero,add_zero,add_div,mul_div_assoc] using hh

include g

theorem cap_limit (hf : Test K f) :
    Tendsto (fun t : ℝ ↦ value ν f (capped G t) / t) atTop (𝓝 (mean μ f)) := by
  obtain ⟨C,a⟩ := fits g
  obtain ⟨D,s⟩ := second g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (error_limit (C + 1 + ν.real K + D * (4 * exp 1)))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hh (b d : ℝ) : b / t - d = (b - t*d)/t := by field_simp
  rw [Real.norm_eq_abs,hh,abs_div,abs_of_pos ht]
  exact div_le_div_of_nonneg_right (rough g a s hf ht.le) ht.le

theorem cap_real (hf : Test K f) :
    Tendsto (fun R : ℝ ↦ value ν f (fun x ↦ min (profile G x) R) / log R)
      atTop (𝓝 (mean μ f)) := by
  refine ((cap_limit g hf).comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp only [Function.comp_apply,value,capped,exp_log hr]

end CapLimit

end Recovery
end
