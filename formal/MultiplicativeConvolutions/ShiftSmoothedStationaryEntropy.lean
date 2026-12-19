import MultiplicativeConvolutions.HaarStationaryEntropyRate
import MultiplicativeConvolutions.ShiftedMeanBound
import MultiplicativeConvolutions.EntropyContinuousMinorants

/-! The original stationary entropy rate is lower semicontinuous on
every norm-bounded family of observation matrices, by continuous
actual shifted-grid finite-block minorants. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy

open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ParametricShiftedClockEntropy
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.EntropyContinuousMinorants
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ)
  (p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s))

omit [Fintype I] in
theorem continuous_physical_embed : Continuous (embedState : ClockGroup I→State I) := by
  apply continuous_pi
  intro i
  have h1 : Continuous (fun c : ClockGroup I=>(c i).1) := continuous_fst.comp (continuous_apply i)
  have h2 : Continuous (fun c : ClockGroup I=>signValue (c i).2) :=
    (continuous_of_discreteTopology : Continuous signValue).comp (continuous_snd.comp (continuous_apply i))
  exact h1.prodMk (h2.mul (Real.continuous_exp.comp h1.neg))

def unitShift : Measure ℝ := volume.restrict (Icc 0 1)

instance unitShift_probability : IsProbabilityMeasure unitShift := by
  constructor
  rw [unitShift,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

instance unitShift_atomless : NoAtoms unitShift := inferInstanceAs (NoAtoms (volume.restrict _))

theorem unitShift_ae_abs_le_one :
    ∀ᵐ ξ ∂Measure.pi (fun _ : J=>unitShift),∀ j,|ξ j|≤1 := by
  rw [ae_all_iff]
  intro j
  apply (measurePreserving_eval (fun _ : J=>unitShift) j).quasiMeasurePreserving.ae
    (p:=fun x : ℝ=>|x|≤1)
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx=>by
    rw [abs_of_nonneg hx.1]
    exact hx.2

def smoothedSteady (K : ℕ) (t : ℝ) (P : J→I→ℝ) : ℝ :=
  ∫ v,smoothedMean C μ g (fun _ : J=>unitShift) K t (P,embedState v.val) ∂normalized s p H

theorem measurable_smoothedMean (K : ℕ) (t : ℝ) :
    Measurable (smoothedMean C μ g (fun _ : J=>unitShift) K t) :=
  (continuous_smoothedMean C μ g (fun _ : J=>unitShift) K t).measurable

theorem smoothMean_band (K : ℕ) (t : ℝ) (q : ReadState I J) :
    0≤smoothedMean C μ g (fun _ : J=>unitShift) K t q ∧
      smoothedMean C μ g (fun _ : J=>unitShift) K t q≤Real.log (Fintype.card (GridWord J K)) := by
  let F := fun c=>averagedShiftGrid C μ g (fun _ : J=>unitShift) K t q c
  have hI : Integrable F (calLaw μ g) :=
    Integrable.of_bound ((measurable_averagedShiftGrid C μ g (fun _ : J=>unitShift) K t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (Eventually.of_forall fun c=>by
        have h := averagedShiftGrid_band C μ g (fun _ : J=>unitShift) K t q c
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  unfold smoothedMean
  exact ⟨integral_nonneg fun c=>(averagedShiftGrid_band C μ g (fun _ : J=>unitShift) K t q c).1,
    (integral_mono hI (integrable_const _) fun c=>(averagedShiftGrid_band C μ g (fun _ : J=>unitShift) K t q c).2).trans_eq (by simp)⟩

theorem continuous_smoothedSteady [IsFiniteMeasure (normalized s p H)] (K : ℕ) (t : ℝ) :
    Continuous (smoothedSteady C μ g s p H K t : (J→I→ℝ)→ℝ) := by
  rw [continuous_iff_seqContinuous]
  intro P Q hPQ
  let F (P : J→I→ℝ) (v : clockGroup s) := smoothedMean C μ g (fun _ : J=>unitShift) K t (P,embedState v.val)
  have hF (P : J→I→ℝ) : Measurable (F P) := (measurable_smoothedMean C μ g K t).comp
    (measurable_const.prodMk (measurable_physical_embed.comp measurable_subtype_coe))
  let L := Real.log (Fintype.card (GridWord J K))
  change Tendsto (fun n=>∫ v,F (P n) v ∂normalized s p H) atTop (𝓝 (∫ v,F Q v ∂normalized s p H))
  apply tendsto_integral_of_dominated_convergence (fun _=>L)
  · intro n
    exact (hF (P n)).aestronglyMeasurable
  · exact integrable_const L
  · intro n
    exact Eventually.of_forall fun v=>by
      have h := smoothMean_band C μ g K t (P n,embedState v.val)
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  · exact Eventually.of_forall fun v=>
      (continuous_smoothedMean C μ g (fun _ : J=>unitShift) K t).continuousAt.tendsto.comp
        (hPQ.prodMk_nhds tendsto_const_nhds)

theorem smoothedSteady_error [IsProbabilityMeasure (normalized s p H)]
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W)
    (P : J→I→ℝ) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) :
    |smoothedSteady C μ g s p H (radius B t+1) t P-steadyEntropy P C B μ g s p H t|≤shiftCost J := by
  let U (v : clockGroup s) := smoothedMean C μ g (fun _ : J=>unitShift) (radius B t+1) t (P,embedState v.val)
  have hUI : Integrable U (normalized s p H) :=
    Integrable.of_bound ((measurable_smoothedMean C μ g _ _).comp
      (measurable_const.prodMk (measurable_physical_embed.comp measurable_subtype_coe))).aestronglyMeasurable _
      (Eventually.of_forall fun v=>by
        have h := smoothMean_band C μ g (radius B t+1) t (P,embedState v.val)
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  refine integral_abs_diff_le (normalized s p H) U (entropyAt P C B μ g s t) hUI
    (entropyAt_integrable P C B μ g s p H t) ?_
  filter_upwards [normalized_carried_by_stateSpace s p (fun _=>W) hW H] with v hv
  have hc (i : I) : |(embedState v.val i).2|≤1 := by
    rw [embedded_validSlope v.val i,←Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (stateSpace_delays s (fun _=>W) v hv i).1
  exact mean_shift_error C μ g (fun _ : J=>unitShift) B t (P,embedState v.val) hB hc unitShift_ae_abs_le_one

theorem lowerSemicontinuous_original_rate_on_budget [IsProbabilityMeasure (normalized s p H)]
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W) (B : ℕ)
    (D : {P : J→I→ℝ // ∀ j,diameterBudget P C j≤B}→ℝ)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (hCorr : ∀ n : ℕ,0<n→∀ P,(steadyEntropy P.val C B μ g s p H n-blockCost J B)/(n:ℝ)≤D P) :
    LowerSemicontinuous D := by
  let X := {P : J→I→ℝ // ∀ j,diameterBudget P C j≤B}
  let G (n : ℕ) (q : X) := steadyEntropy q.val C B μ g s p H n
  let F (n : ℕ) (q : X) := smoothedSteady C μ g s p H (radius B n+1) n q.val
  have hClose (n : ℕ) (q : X) : |F n q-G n q|≤shiftCost J :=
    smoothedSteady_error C μ g s p H W hW q.val B q.property n
  have hCont (n : ℕ) : Continuous (F n) :=
    (continuous_smoothedSteady C μ g s p H (radius B n+1) n).comp continuous_subtype_val
  exact lowerSemicontinuous_rate G F D (blockCost J B) (shiftCost J) hLimit hCorr hClose hCont

end MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy
