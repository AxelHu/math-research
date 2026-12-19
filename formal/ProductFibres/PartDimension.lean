import ConditionalPowers.FibreMeasure
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Compare local dimensions on an absolutely continuous part.
The input and output definitions both use open balls. Closed balls
occur only in the application of differentiation of measures. -/
noncomputable section
namespace ProductFibres.Slopes

open ConditionalPowers.FibreMeasure MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν μ : Measure X}
  {x : X} {d : ℝ}

theorem scale {c : ℝ} (hc : 0 < c)
    (h : Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun r => log (ν.real (ball x (c*r))) / log r) (𝓝[>] 0) (𝓝 d) := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hu : Tendsto (fun r => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul c,
      hp.mono fun _ hr => mul_pos hc hr⟩
  have he : Tendsto (fun r => log c/log r + 1) (𝓝[>] 0) (𝓝 (0+1)) :=
    (tendsto_const_nhds.div_atBot tendsto_log_nhdsGT_zero).add_const _
  have hlim := (h.comp hu).mul he
  rw [zero_add,mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hp,tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0),
    (tendsto_log_nhdsGT_zero.comp hu).eventually (eventually_lt_atBot 0)]
    with r hr hl he'
  change log (c*r) < 0 at he'
  change log (ν.real (ball x (c*r))) / log (c*r) * (log c/log r + 1) = _
  rw [show log c/log r + 1 = log (c*r)/log r by
    rw [log_mul hc.ne' hr.ne',add_div,div_self hl.ne]]
  rw [← mul_div_assoc,div_mul_cancel₀ _ he'.ne]

theorem closed [IsFiniteMeasure ν] (hx : x ∈ ν.support)
    (h : Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun r => log (ν.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 d) := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hs := hp.and (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0))
  have hcmp : ∀ᶠ r in 𝓝[>] 0, log (ν.real (ball x (2*r))) / log r ≤
      log (ν.real (closedBall x r)) / log r ∧
      log (ν.real (closedBall x r)) / log r ≤ localSlope ν x r := by
    filter_upwards [hs] with r hr
    have hv : 0 < ν.real (ball x r) := ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds _ hr.1)).ne' (measure_ne_top _ _)
    have h₁ : ν.real (ball x r) ≤ ν.real (closedBall x r) := measureReal_mono ball_subset_closedBall
    have h₂ : ν.real (closedBall x r) ≤ ν.real (ball x (2*r)) :=
      measureReal_mono (closedBall_subset_ball (by linarith [hr.1]))
    exact ⟨div_le_div_of_nonpos_of_le hr.2.le (log_le_log (hv.trans_le h₁) h₂),
      div_le_div_of_nonpos_of_le hr.2.le (log_le_log hv h₁)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (scale (by norm_num : (0:ℝ)<2) h) h
    (hcmp.mono fun _ h => h.1) (hcmp.mono fun _ h => h.2)

variable [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [IsFiniteMeasure ν] [IsFiniteMeasure μ]

/-- If a nonzero finite exact-dimensional measure is absolutely continuous
with respect to another finite exact-dimensional measure, their dimensions
agree. There is no uniform bound on the density in the hypotheses. -/
theorem part {e : ℝ} (hn : ν ≠ 0) (hac : ν ≪ μ) (hν : exactLocal ν d) (hμ : exactLocal μ e) :
    d = e := by
  haveI : (ae ν).NeBot := ae_neBot.mpr hn
  have good : ∀ᵐ x ∂ν, Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 d) ∧
      Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 e) ∧ x ∈ ν.support ∧ x ∈ μ.support ∧
      Tendsto (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
        (𝓝 (ν.rnDeriv μ x)) ∧ 0 < ν.rnDeriv μ x ∧ ν.rnDeriv μ x ≠ ∞ := by
    filter_upwards [hν,hac.ae_le hμ,Measure.support_mem_ae (μ:=ν),
      hac.ae_le (Measure.support_mem_ae (μ:=μ)),
      hac.ae_le (Besicovitch.ae_tendsto_rnDeriv ν μ),Measure.rnDeriv_pos hac,
      hac.ae_le (ν.rnDeriv_ne_top μ)] with _ hd he hx hy ht hp hf
    exact ⟨hd,he,hx,hy,ht,hp,hf⟩
  obtain ⟨x,hd,he,hx,hy,ht,hpos,hfin⟩ := good.exists
  have h := (((ENNReal.tendsto_toReal hfin).comp ht).log
    (ENNReal.toReal_pos hpos.ne' hfin).ne').div_atBot tendsto_log_nhdsGT_zero
  have hlim := h.add (closed hy he)
  rw [zero_add] at hlim
  refine tendsto_nhds_unique (closed hx hd) (hlim.congr' ?_)
  filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r hr
  have ha : 0 < ν.real (closedBall x r) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  have hb : 0 < μ.real (closedBall x r) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hy _ (closedBall_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  simp only [Function.comp_apply,ENNReal.toReal_div]
  change log (ν.real (closedBall x r)/μ.real (closedBall x r))/log r + _ = _
  rw [log_div ha.ne' hb.ne',← add_div,sub_add_cancel]

end ProductFibres.Slopes
