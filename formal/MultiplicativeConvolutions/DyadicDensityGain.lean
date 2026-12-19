import MultiplicativeConvolutions.LpDensityIdentification
import MultiplicativeConvolutions.GeometricBandSummability
/-! The final interpolation and density identification of Section 6, with only the displayed localized L¹ frequency-band estimate left as input. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicDensityGain
open Filter MeasureTheory Set
open MultiplicativeConvolutions.DyadicAbsoluteContinuity MultiplicativeConvolutions.DyadicSchwartzCutoff
open MultiplicativeConvolutions.GeometricBandSummability MultiplicativeConvolutions.LpDensityIdentification
open MultiplicativeConvolutions.ScaledSchwartzBands MultiplicativeConvolutions.ScaledBandTaylor MultiplicativeConvolutions.MeasureBandConvolution
open scoped ENNReal SchwartzMap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
def coeff (μ : Measure V) (ψ : 𝓢(V,ℂ)) := SchwartzMap.seminorm ℝ 0 0 ψ*μ.real univ
omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem coeff_nonneg (μ : Measure V) (ψ : 𝓢(V,ℂ)) : 0≤coeff μ ψ :=
  mul_nonneg (apply_nonneg _ _) ENNReal.toReal_nonneg
omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem sup_bound (μ : Measure V) [IsFiniteMeasure μ] (ψ : 𝓢(V,ℂ)) (n : ℕ) (x : V) :
    ‖smoothLaw μ (scaledBand ((2:ℝ)^n) ψ) x‖≤coeff μ ψ*((2:ℝ)^Module.finrank ℝ V)^n := by
  have h:=norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall (fun y : V=>scaledBand_bounded (N:=(2:ℝ)^n) (by positivity) ψ (x-y)))
  calc
    _ ≤ _ := h
    _ = _ := by rw [←pow_mul, Nat.mul_comm n, pow_mul];unfold coeff;ring

theorem actual_density_of_band_power (μ : Measure V) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {A q : ℝ} (hA : 0≤A) (hq : 0≤q) (hq1 : q<1)
    (hband : ∀ᶠ n in atTop,(∫ x,‖smoothLaw μ (scaledBand ((2:ℝ)^n) (baseBand V)) x‖)≤A*q^n) :
    μ≪volume ∧ ∃ η : ℝ,0<η ∧ MemLp (fun x=>(μ.rnDeriv volume x).toReal) (ENNReal.ofReal (1+η)) volume := by
  let v:=(2:ℝ)^Module.finrank ℝ V
  obtain ⟨η,hη,hsmall⟩:= select_exponent hq1 (v:=v) (by dsimp [v];positivity)
  let p:=ENNReal.ofReal (1+η)
  let f (n : ℕ) (x : V):=(dyadicSmooth μ n x).re
  let d (n : ℕ):=f (n+1)-f n
  let b (n : ℕ) (x : V):=smoothLaw μ (scaledBand ((2:ℝ)^n) (baseBand V)) x
  have hi (n : ℕ) : Integrable (f n):=(dyadicSmooth_integrable μ n).re
  have hd (n : ℕ) : Integrable (d n):=(hi _).sub (hi _)
  have hb (n : ℕ) : Integrable (b n):=smoothLaw_integrable μ (scaledBand_integrable (by positivity) (baseBand V)) (scaledBand_continuous _)
  have he (n : ℕ) (x : V) : ‖d n x‖≤‖b n x‖ := by
    change |(dyadicSmooth μ (n+1) x).re-(dyadicSmooth μ n x).re|≤_
    rw [←Complex.sub_re,dyadicSmooth_stage_difference μ n x];exact Complex.abs_re_le_norm _
  have hreal : ∀ᶠ n in atTop,(∫ x,‖d n x‖)≤A*q^n := hband.mono (fun n hn=>(integral_mono (hd n).norm (hb n).norm (he n)).trans hn)
  have hac:=actual_ac_of_summable_dyadic_bands μ (summable_masses hq hq1 hband)
  refine ⟨hac,η,hη,identify μ hac (p:=p) (by dsimp [p];rw [ENNReal.one_le_ofReal];linarith) ?_
    (summable_masses (f:=d) hq hq1 hreal) ?_⟩
  · intro n
    apply finite_norm (hi n) (mul_nonneg (coeff_nonneg μ (lowPass V)) (pow_nonneg (by dsimp [v];positivity : 0≤v) n)) hη.le
    exact Eventually.of_forall (fun x=>(Complex.abs_re_le_norm _).trans (sup_bound μ (lowPass V) n x))
  · exact summable_norms (f:=d) hd hA (coeff_nonneg μ (baseBand V)) hq (by dsimp [v];positivity) hη hsmall hreal
      (fun n=>Eventually.of_forall (fun x=>(he n x).trans (sup_bound μ (baseBand V) n x)))
end MultiplicativeConvolutions.DyadicDensityGain
