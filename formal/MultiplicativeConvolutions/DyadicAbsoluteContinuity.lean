import MultiplicativeConvolutions.DyadicWeakApprox
import MultiplicativeConvolutions.Density

/-! Assemble the actual cutoff, true dyadic convolution differences,
and weak convergence into the L1-band absolute-continuity criterion. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicAbsoluteContinuity
open Set Filter MeasureTheory Topology Complex
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.ScaledBandTaylor
open MultiplicativeConvolutions.DyadicSchwartzCutoff
open MultiplicativeConvolutions.DyadicWeakApprox

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def dyadicSmooth (μ : Measure V) (n : ℕ) (x : V) :=
  smoothLaw μ (scaledBand ((2:ℝ)^n) (lowPass V)) x

theorem dyadicSmooth_integrable (μ : Measure V) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (dyadicSmooth μ n) :=
  smoothLaw_integrable μ (scaledBand_integrable (by positivity) (lowPass V))
    (scaledBand_continuous (lowPass V))

theorem dyadicSmooth_stage_difference (μ : Measure V) [IsFiniteMeasure μ] (n : ℕ) (x : V) :
    dyadicSmooth μ (n+1) x-dyadicSmooth μ n x =
      smoothLaw μ (scaledBand ((2:ℝ)^n) (baseBand V)) x := by
  have hi (k : ℕ) : Integrable (fun y=>scaledBand ((2:ℝ)^k) (lowPass V) (x-y)) μ :=
    Integrable.of_bound ((scaledBand_continuous (N:=(2:ℝ)^k) (lowPass V)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable _
      (Eventually.of_forall (fun y=>scaledBand_bounded (by positivity) (lowPass V) (x-y)))
  unfold dyadicSmooth smoothLaw
  rw [←integral_sub (hi (n+1)) (hi n)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [pow_succ,mul_comm ((2:ℝ)^n) 2]
  exact dyadic_difference ((2:ℝ)^n) (x-y)

theorem actual_ac_of_summable_dyadic_bands (μ : Measure V) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (h : Summable (fun n : ℕ=>∫ x,‖smoothLaw μ (scaledBand ((2:ℝ)^n) (baseBand V)) x‖)) :
    μ ≪ volume := by
  let f (n : ℕ) (x : V) := (dyadicSmooth μ n x).re
  have hfi (n : ℕ) : Integrable (f n) := (dyadicSmooth_integrable μ n).re
  have hd (n : ℕ) (x : V) :
      ‖f (n+1) x-f n x‖≤‖smoothLaw μ (scaledBand ((2:ℝ)^n) (baseBand V)) x‖ := by
    change |(dyadicSmooth μ (n+1) x).re-(dyadicSmooth μ n x).re|≤_
    rw [←Complex.sub_re,dyadicSmooth_stage_difference μ n x]
    exact Complex.abs_re_le_norm _
  refine MultiplicativeConvolutions.ac_of_summable_bands f hfi
    (Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)) (fun n=>?_) h) ?_
  · exact integral_mono ((hfi (n+1)).sub (hfi n)).norm
      (smoothLaw_integrable μ (scaledBand_integrable (by positivity) (baseBand V))
        (scaledBand_continuous (baseBand V))).norm (hd n)
  · intro g hg hg1
    let z (x : V) : ℂ := g x
    have hz : Continuous z := Complex.continuous_ofReal.comp hg
    have hz1 (x : V) : ‖z x‖≤1 := by simpa only [z,Complex.norm_real] using hg1 x
    have H := tendsto_dyadic_weak μ hz hz1
    have Hi (n : ℕ) : Integrable (fun x=>z x*dyadicSmooth μ n x) :=
      (dyadicSmooth_integrable μ n).bdd_mul hz.aestronglyMeasurable (Eventually.of_forall hz1)
    have Hz : Integrable z μ := Integrable.of_bound hz.aestronglyMeasurable 1 (Eventually.of_forall hz1)
    have HA (n : ℕ) : (∫ x,z x*dyadicSmooth μ n x).re=(∫ x,g x*f n x) := by
      have Hn := integral_re (Hi n)
      change (∫ x,(z x*dyadicSmooth μ n x).re)=(∫ x,z x*dyadicSmooth μ n x).re at Hn
      refine Hn.symm.trans ?_
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,f]
    have HB : (∫ x,z x ∂μ).re=(∫ x,g x ∂μ) := by
      have Hμ := integral_re Hz
      change (∫ x,(z x).re ∂μ)=(∫ x,z x ∂μ).re at Hμ
      simpa only [z,Complex.ofReal_re] using Hμ.symm
    have H' := Complex.continuous_re.continuousAt.tendsto.comp H
    change Tendsto (fun n=>(∫ x,z x*dyadicSmooth μ n x).re) atTop (𝓝 (∫ x,z x ∂μ).re) at H'
    simpa only [HA,HB] using H'

end MultiplicativeConvolutions.DyadicAbsoluteContinuity
