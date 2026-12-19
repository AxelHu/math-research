import MultiplicativeConvolutions.ClockOutgoingWeights

/-! Strict stationarity for the normalized Haar-weighted law and the
actual finite word probabilities with their chronological guards. -/
noncomputable section
namespace MultiplicativeConvolutions.NormalizedClockStationarity

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockOutgoingWeights
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {n : I→ℕ}

theorem measurable_outgoingArm {J : Type*} [Fintype J] (p d : J→ℝ) (t : ℝ) (w : List J) :
    Measurable fun c => outgoingArm p d c t w := by
  unfold outgoingArm cutGuard
  apply Measurable.ite
  · have hg : MeasurableSet {c : ℝ | ∀ j,w.reverse.head?=some j→c+duration d w-d j<t} := by
      rw [show {c : ℝ | ∀ j,w.reverse.head?=some j→c+duration d w-d j<t} =
        ⋂ j, {c : ℝ | w.reverse.head?=some j→c+duration d w-d j<t} by ext c; simp]
      apply MeasurableSet.iInter
      intro j
      by_cases hj : w.reverse.head?=some j
      · simp only [hj,true_implies]
        exact measurableSet_lt ((measurable_id.add_const _).sub_const _) measurable_const
      · simp only [hj,false_implies]
        exact MeasurableSet.univ
    exact (measurableSet_le measurable_const (measurable_id.add_const _)).inter hg
  · exact measurable_const
  · exact measurable_const

theorem measurable_kernel (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (N : ℕ) (t : ℝ) (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) :
    Measurable (kernel s p N t f) := by
  unfold kernel
  apply Finset.measurable_sum
  intro w _
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ =>
      (measurable_outgoingArm _ _ _ _).comp (continuous_delay s i).measurable
  · exact hf.comp (measurable_id.add_const _)

theorem normalized_stationary_integral (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (hN : t<(N+1:ℝ)*a)
    (μ : Measure (clockGroup s)) [μ.IsAddHaarMeasure]
    (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v,kernel s p (N+1) t f v ∂normalized s p μ =
      ∫⁻ v,f v ∂normalized s p μ := by
  simp only [normalized,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul μ (measurable_density s p) (measurable_kernel s p _ _ f hf),
    lintegral_withDensity_eq_lintegral_mul μ (measurable_density s p) hf,Pi.mul_apply]
  simp_rw [←transitionIntegral_factor s p hp hp1]
  rw [haar_stationary_integral s p hp hp1 ha hA N t ht hN μ f hf]

end MultiplicativeConvolutions.NormalizedClockStationarity
