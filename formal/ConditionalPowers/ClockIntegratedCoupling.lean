import ConditionalPowers.ClockAverageEnvelope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! A uniform per-address Cesaro estimate passes to the actual
expected observation by Fubini and the probability normalization. -/
noncomputable section
namespace ConditionalPowers.ClockIntegratedCoupling
open MeasureTheory Measure Set Filter Topology ClockAverageEnvelope
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem probability_average_of_uniform_path_error (p : Measure Ω) [IsProbabilityMeasure p]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ→Ω→ℝ)
    (hf : Integrable (Function.uncurry f) (μ.prod p))
    {T D : ℝ} (hT : 0<T)
    (hPath : ∀ᵐ z ∂p, |∫ r,f r z ∂μ|/T≤D) :
    |∫ r,∫ z,f r z ∂p ∂μ|/T≤D := by
  rw [integral_integral_swap hf]
  apply (div_le_iff₀ hT).mpr
  rw [←Real.norm_eq_abs]
  have H : ∀ᵐ z ∂p,‖∫ r,f r z ∂μ‖≤D*T :=
    hPath.mono (fun z hz=>by rw [Real.norm_eq_abs]; exact (div_le_iff₀ hT).mp hz)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const H

theorem probability_average_pair_error (p : Measure Ω) [IsProbabilityMeasure p]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f g : ℝ→Ω→ℝ)
    (hf : Integrable (Function.uncurry f) (μ.prod p))
    (hg : Integrable (Function.uncurry g) (μ.prod p))
    {T D : ℝ} (hT : 0<T)
    (hPath : ∀ᵐ z ∂p, |(∫ r,f r z ∂μ)-(∫ r,g r z ∂μ)|/T≤D) :
    |(∫ r,∫ z,f r z ∂p ∂μ)-(∫ r,∫ z,g r z ∂p ∂μ)|/T≤D := by
  have H : Integrable (Function.uncurry (fun r z=>f r z-g r z)) (μ.prod p) := hf.sub hg
  have e : (∫ r,∫ z,f r z-g r z ∂p ∂μ)=
      (∫ r,∫ z,f r z ∂p ∂μ)-(∫ r,∫ z,g r z ∂p ∂μ) := by
    have hF : Integrable (fun r=>∫ z,f r z ∂p) μ := hf.integral_prod_left
    have hG : Integrable (fun r=>∫ z,g r z ∂p) μ := hg.integral_prod_left
    rw [←integral_sub hF hG]
    apply integral_congr_ae
    filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with r h1 h2
    exact integral_sub h1 h2
  rw [←e]
  apply probability_average_of_uniform_path_error p μ _ H hT
  filter_upwards [hPath,hf.prod_left_ae,hg.prod_left_ae] with z hz h1 h2
  have hF : Integrable (fun r=>f r z) μ := h1
  have hG : Integrable (fun r=>g r z) μ := h2
  rwa [integral_sub hF hG]

/-- The generic common-address coupling estimate with an actual
finite clock family, actual boundary counts and both time and
address integration. It only assumes integrability of the two
observation fields and the deterministic synchronized-time bound. -/
theorem averaged_clock_error {I : Type*} [Fintype I] {A : I→Type*}
    (p : Measure Ω) [IsProbabilityMeasure p] (d : ∀ i,A i→ℝ) (z : Ω→∀ i,ℕ→A i)
    (a b : I→ℝ) (N : ℕ) {T L C ε : ℝ} (hT : 0<T) (hL : ((N+1:ℕ):ℝ)≤L*T)
    (hε : 0≤ε) (hC : 0≤C) (f g : ℝ→Ω→ℝ)
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod p))
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod p))
    (hB : ∀ t q,‖f t q-g t q‖≤C)
    (hG : ∀ q t,t∉badTimes d (z q) a b N → ‖f t q-g t q‖≤ε) :
    |(∫ r in Icc 0 T,∫ q,f r q ∂p)-(∫ r in Icc 0 T,∫ q,g r q ∂p)|/T ≤
      ε+C*L*(∑ i,|a i-b i|) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  letI : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  apply probability_average_pair_error p μ f g hf hg hT
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae] with q hfq hgq
  exact averaging_with_clock_mismatches d (z q) a b N hT hL hε hC
    (fun r=>f r q) (fun r=>g r q) hfq hgq (fun t=>hB t q) (hG q)

#print axioms probability_average_pair_error
#print axioms averaged_clock_error
end ConditionalPowers.ClockIntegratedCoupling
