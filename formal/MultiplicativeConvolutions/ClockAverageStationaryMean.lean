import MultiplicativeConvolutions.ActualClockCesaroDefect

/-! The actual finite-time average retains the fixed stationary mean
and satisfies the same uniform bounds as its observable. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockAverageStationaryMean

open Filter MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open scoped Classical BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ}
variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
variable (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

theorem averageReal_in_band (hs : ∀ i j,0 < |s i j|) {T : ℝ} (hT : 0<T)
    (v : clockGroup s) (f : clockGroup s→ℝ) (hf : Measurable f) (h0 : ∀ z,0≤f z)
    {M : ℝ} (hM : 0≤M) (hB : ∀ z,f z≤M) :
    0≤averageReal s ha hA μ T f v ∧ averageReal s ha hA μ T f v≤M := by
  have hX (t : ℝ) := expectReal_in_band s ha hA μ hs t f v hf h0 hM hB
  let R := volume.restrict (Icc (0:ℝ) T)
  have hR : volume (Icc (0:ℝ) T)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr hR
  have he : Measurable (fun t : ℝ=>expectReal s ha hA μ t f v) :=
    (measurable_expectReal s ha hA μ hs f hf h0).comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : ℝ=>v))
  have hi : Integrable (fun t : ℝ=>expectReal s ha hA μ t f v) R :=
    Integrable.of_bound he.aestronglyMeasurable M (Filter.Eventually.of_forall (fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hX t).1]
      exact (hX t).2))
  have hI : (∫ t,expectReal s ha hA μ t f v ∂R)≤M*T := by
    refine (integral_mono_ae hi (integrable_const M)
      (Filter.Eventually.of_forall fun t=>(hX t).2)).trans_eq ?_
    rw [integral_const]
    change (R Set.univ).toReal*M=_
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,mul_comm]
  constructor
  · exact div_nonneg (integral_nonneg fun t=>(hX t).1) hT.le
  · exact (div_le_iff₀ hT).mpr hI

theorem averageReal_stationary_mean (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) {T : ℝ} (hT : 0<T)
    (U : Measure (clockGroup s)) [U.IsAddHaarMeasure] {B : ℝ}
    (hUB : ∀ i j,clockDuration (s i) j≤B)
    (f : clockGroup s→ℝ) (hf : Measurable f) (h0 : ∀ z,0≤f z) {M : ℝ} (hM : 0≤M) (hB : ∀ z,f z≤M) :
    (∫ v,averageReal s ha hA μ T f v ∂normalized s p U) = ∫ v,f v ∂normalized s p U := by
  let Q := normalized s p U
  let R := volume.restrict (Icc (0:ℝ) T)
  let F (p : ℝ×clockGroup s) := expectReal s ha hA μ p.1 f p.2
  letI : IsProbabilityMeasure Q := normalized_probability s p hp hp1 ha hA hUB U
  have hR : volume (Icc (0:ℝ) T)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr hR
  have hF : Measurable F := measurable_expectReal s ha hA μ hs f hf h0
  have hFi : Integrable F (R.prod Q) :=
    Integrable.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall (fun t=>by
      have h := expectReal_in_band s ha hA μ hs t.1 f t.2 hf h0 hM hB
      change |F t|≤M
      rw [abs_of_nonneg h.1]; exact h.2))
  change (∫ v,(∫ t,F (t,v) ∂R)/T ∂Q)=∫ v,f v ∂Q
  rw [integral_div,←integral_prod_symm _ hFi,integral_prod _ hFi]
  have he : (∫ t,∫ v,F (t,v) ∂Q ∂R)=∫ _ : ℝ,(∫ v,f v ∂Q) ∂R := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
    exact expectReal_stationary s ha hA μ hs p hp hp1 hμ t ht.1 U f hf h0 M hB
  rw [he,integral_const]
  change ((R Set.univ).toReal*(∫ v,f v ∂Q))/T=_
  rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,mul_comm T,
    mul_div_cancel_right₀ _ hT.ne']

end MultiplicativeConvolutions.ClockAverageStationaryMean
