import MultiplicativeConvolutions.HaarStationaryEntropyRate
import MultiplicativeConvolutions.SameKernelGridEntropy
import MultiplicativeConvolutions.ShiftedMeanBound

/-! The original stationary entropy rate is intrinsic to the kernel of
the observation, including readouts in different finite dimensions. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalRateKernelInvariant

open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.SameKernelGridEntropy
open scoped Classical ENNReal BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ)
  (p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s))

def matrixLinear {J : Type*} (P : J→I→ℝ) : (I→ℝ)→ₗ[ℝ](J→ℝ) where
  toFun := matrixRead P
  map_add' := fun x y=>funext fun j=>by
    have h := matrixRead_add_scaled P x y 1 j
    simpa only [one_mul] using h
  map_smul' := fun r x=>funext fun j=>by
    unfold matrixRead
    change (∑ i,P j i*(r*x i))=r*(∑ i,P j i*x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring

theorem steady_same_kernel_error [IsProbabilityMeasure (normalized s p H)]
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W)
    (P : J→I→ℝ) (Q : K→I→ℝ) (B N : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B) (hN : ∀ k,diameterBudget Q C k≤N)
    (hker : LinearMap.ker (matrixLinear P)=LinearMap.ker (matrixLinear Q)) :
    ∃ L : ℝ,0≤L ∧ ∀ t,|steadyEntropy P C B μ g s p H t-steadyEntropy Q C N μ g s p H t|≤L := by
  obtain ⟨L,hL,hCompare⟩ := linear_fibers_bounded_entropy (X:=Letters m) (matrixLinear P) (matrixLinear Q) hker
  refine ⟨L,hL,fun t=>?_⟩
  have hCal (v : clockGroup s) (hv : v∈clockStateSpace s (fun _=>W)) (c : Flat V) :
      |calEntropy P C B μ g t (embedState v.val) c-calEntropy Q C N μ g t (embedState v.val) c|≤L := by
    let c₀ := embedState v.val
    have hc (i : I) : |(c₀ i).2|≤1 := by
      rw [embedded_validSlope v.val i,←Real.exp_zero,Real.exp_le_exp]
      exact neg_nonpos.mpr (stateSpace_delays s _ v hv i).1
    have hF : Measurable (obs P C c₀) := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
    have hG : Measurable (obs Q C c₀) := (measurable_obs Q C).comp (measurable_const.prodMk measurable_id)
    have hbound (B' : ℕ) {z : ℝ} (hz : |z|≤B') :
        -(radius B' t:ℝ)≤Real.exp t*z ∧ Real.exp t*z≤(radius B' t:ℝ) := by
      apply abs_le.mp
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp t*(B':ℝ) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
        _ ≤ 2*Real.exp t*(B':ℝ) := by nlinarith [mul_nonneg (Real.exp_pos t).le (show 0≤(B':ℝ) by positivity)]
        _ ≤ _ := radius_bound B' t
    have h := hCompare (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
      (centeredObserved C c₀) hF hG (Real.exp t) (fun _=>0) (fun _=>0) (radius B t) (radius N t)
      (Eventually.of_forall fun x j=>by simpa only [add_zero] using hbound B ((readout_bound P C c₀ hc x j).trans (hB j)))
      (Eventually.of_forall fun x k=>by simpa only [add_zero] using hbound N ((readout_bound Q C c₀ hc x k).trans (hN k)))
    simp only [add_zero] at h
    exact h
  have hAt : ∀ᵐ v ∂normalized s p H, |entropyAt P C B μ g s t v-entropyAt Q C N μ g s t v|≤L := by
    filter_upwards [normalized_carried_by_stateSpace s p (fun _=>W) hW H] with v hv
    let c₀ := embedState v.val
    have hI : Integrable (fun c=>calEntropy P C B μ g t c₀ c) (calLaw μ g) :=
      integrable_calendar_entropy P C B μ g (calLaw μ g) t (fun c=>(c₀,c))
        (measurable_const.prodMk measurable_id)
    have hJ : Integrable (fun c=>calEntropy Q C N μ g t c₀ c) (calLaw μ g) :=
      integrable_calendar_entropy Q C N μ g (calLaw μ g) t (fun c=>(c₀,c))
        (measurable_const.prodMk measurable_id)
    exact integral_abs_diff_le (calLaw μ g) _ _ hI hJ (Eventually.of_forall (hCal v hv))
  exact integral_abs_diff_le (normalized s p H) _ _ (entropyAt_integrable P C B μ g s p H t)
    (entropyAt_integrable Q C N μ g s p H t) hAt

theorem original_rates_equal_of_equal_kernel [IsProbabilityMeasure (normalized s p H)]
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W)
    (P : J→I→ℝ) (Q : K→I→ℝ) (B N : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B) (hN : ∀ k,diameterBudget Q C k≤N)
    (hker : LinearMap.ker (matrixLinear P)=LinearMap.ker (matrixLinear Q))
    (D₁ D₂ : ℝ)
    (h₁ : Tendsto (fun t=>steadyEntropy P C B μ g s p H t/t) atTop (𝓝 D₁))
    (h₂ : Tendsto (fun t=>steadyEntropy Q C N μ g s p H t/t) atTop (𝓝 D₂)) : D₁=D₂ := by
  obtain ⟨L,_,hL⟩ := steady_same_kernel_error C μ g s p H W hW P Q B N hB hN hker
  exact rates_equal_of_bounded_error (steadyEntropy P C B μ g s p H)
    (steadyEntropy Q C N μ g s p H) D₁ D₂ L h₁ h₂ (Eventually.of_forall hL)

end MultiplicativeConvolutions.OriginalRateKernelInvariant
