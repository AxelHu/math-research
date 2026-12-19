import ObservedBands.ShiftEnergy.Collision

/-! A bounded complex weight is harmless in the low-pass argument.
The estimate detects the mass of a small preimage under any measurable map. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric PeakFlat.LowPassSchwartz
open PeakFlat.ActualFourierLaw

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] {f : Z → ℂ}
  {p : Z → Y} {ν : Measure Z} [IsFiniteMeasure ν] {κ : Measure Y} [IsProbabilityMeasure κ]

theorem weighted_swap (κ : Measure Y) [IsProbabilityMeasure κ] (hp : Measurable p)
    (hf : Good ν f) :
    (∫ y, (∫ z, f z*phase (p z) y ∂ν) ∂κ)=
      ∫ z, f z*fourier κ (p z) ∂ν := by
  let F (y : Y) (z : Z) := f z*phase (p z) y
  have hm : Measurable (fun a : Y×Z => phase (p a.2) a.1) := by
    have hc : Continuous (fun b : Y×Y => phase b.1 b.2) := by unfold phase; fun_prop
    exact hc.measurable.comp ((hp.comp measurable_snd).prodMk measurable_fst)
  have hb : ∀ᵐ a ∂κ.prod ν, ‖f a.2‖≤1 :=
    Measure.quasiMeasurePreserving_snd.ae hf.bounded
  have hi : Integrable (Function.uncurry F) (κ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono'
      (hf.measurable.comp_snd.mul hm.aestronglyMeasurable) ?_
    filter_upwards [hb] with a ha
    simpa only [Function.uncurry,F,norm_mul,phase_norm,mul_one] using ha
  refine (integral_integral_swap hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [F]
  rw [fourier_eq_integral]
  exact integral_const_mul (f z) (phase (p z))

omit [FiniteDimensional ℝ Y] in
theorem weighted_cut (hκ : ∀ v : Y, 1≤‖v‖ → (∫ y, phase v y ∂κ)=0)
    (hp : Measurable p) (hf : Good ν f) :
    ‖∫ z, f z*fourier κ (p z) ∂ν‖ ≤ ν.real {z | ‖p z‖≤1} := by
  let U := {z | ‖p z‖≤1}
  have hu : MeasurableSet U := measurableSet_le hp.norm measurable_const
  have hi : Integrable (U.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const _).indicator hu
  have h := norm_integral_le_integral_norm (μ:=ν) (fun z => f z*fourier κ (p z))
  have hle : ∀ᵐ z ∂ν, ‖f z*fourier κ (p z)‖ ≤ U.indicator (fun _ => (1:ℝ)) z := by
    filter_upwards [hf.bounded] with z hz
    by_cases hx : z∈U
    · rw [Set.indicator_of_mem hx,norm_mul]
      exact mul_le_one₀ hz (norm_nonneg _) (fourier_norm_le_one κ _)
    · have hn : 1≤‖p z‖ := le_of_not_ge hx
      rw [Set.indicator_of_notMem hx,fourier_eq_integral,hκ _ hn,mul_zero,norm_zero]
  have hh := h.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) hi hle)
  rwa [integral_indicator hu,setIntegral_const,smul_eq_mul,mul_one] at hh

end ShiftEnergy
