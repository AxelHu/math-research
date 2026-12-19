import MultiplicativeConvolutions.IntegratedPrefixEndpoints
import MultiplicativeConvolutions.UnitPrefixCenterEntropy
import MultiplicativeConvolutions.AveragedTaggedIncrement
import MultiplicativeConvolutions.SelectedShiftTelescope
import MultiplicativeConvolutions.UniformAnnulusCover
import MultiplicativeConvolutions.CompactStrictReadout

/-! The true unit-grid stopped-prefix entropy is within a fixed constant of the full Haar stationary entropy at every duration. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarUnitPrefixRate
open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.ParametricShiftedClockEntropy
open MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.OriginalEntropyUniformLower
open MultiplicativeConvolutions.EntropyContinuousMinorants
open MultiplicativeConvolutions.UniformLowerCompactFamily
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.CompactCalendarExponentialTail
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)


open MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail
open MultiplicativeConvolutions.JointUniformCalendarTail


open MultiplicativeConvolutions.JointCompactOriginalCalendarTail
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.HaarTransportJointException
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.IndependentCalendarPosterior


open MultiplicativeConvolutions.HaarProjectedDisplacementLower
open MultiplicativeConvolutions.HaarDisplacementUpperTail
open MultiplicativeConvolutions.HaarDisplacementUpperTailAllRates
open MultiplicativeConvolutions.HaarNestedDisplacementEntropy
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit


open MultiplicativeConvolutions.HaarDisplacementDeficit
open MultiplicativeConvolutions.DisplacementLargeScale
open MultiplicativeConvolutions.OriginalDisplacementExclusion
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.TransverseProjectionFamily


open MultiplicativeConvolutions.HaarUniformDisplacementExclusion
open MultiplicativeConvolutions.HaarCalendarJumpScore
open MultiplicativeConvolutions.HaarDecodedCalendarTail
open MultiplicativeConvolutions.HaarShiftWindowSelection
open MultiplicativeConvolutions.AverageConditionalJumpProbability
open MultiplicativeConvolutions.JumpShiftResolution
open MultiplicativeConvolutions.OriginalCalendarJumpInequality
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.HaarShiftedPrefixInformation
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.HaarExactCalendarInformation


open MultiplicativeConvolutions.HaarOriginalJumpBound
open MultiplicativeConvolutions.OriginalExchangeInformationGrowth

open MultiplicativeConvolutions.HaarCommonJumpWindow
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.StationaryMiddleCover
open MultiplicativeConvolutions.UniformAnnulusCover
open MultiplicativeConvolutions.AveragedTaggedIncrement
open MultiplicativeConvolutions.SelectedShiftTelescope
open MultiplicativeConvolutions.ActualPhysicalStationarity
open MultiplicativeConvolutions.IntegratedPrefixEndpoints
open MultiplicativeConvolutions.RawPrefixReadout
open MultiplicativeConvolutions.UnitPrefixCenterEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
attribute [local irreducible] rawAt calEntropy
set_option maxHeartbeats 750000 in
include hMaps hde hs hs₀ hδ hE hD hp hp1 hW in
theorem actual_unit_prefix_steady_gap (P : Budget (J:=J) C B) (n : ℝ) :
    let G := normalized s p H
    let Q := G.prod (calLaw μ g)
    let F := physicalCalendarPair (V:=V) s
    |rawMean P.val C μ g e hδ hE Q F n 1 (fun _=>0)-steadyEntropy P.val C B μ g s p H n|≤centerCost J B := by
  intro G Q F
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  let R (x : clockGroup s×Flat V) := rawAt P.val C μ g e hδ hE n 1 (F x) (0:J→ℝ)
  let A (x : clockGroup s×Flat V) := calEntropy P.val C B μ g n (F x).1 (F x).2
  have hR : Integrable R Q := raw_integrable P.val C μ g e hδ hE Q F hF hPos n 1 _ measurable_const
  have hA : Integrable A Q := integrable_calendar_entropy P.val C B μ g Q n F hF
  have hAE : ∀ᵐ x ∂Q,|R x-A x|≤centerCost J B := by
    let A₀ (x : clockGroup s×Flat V) : (State I×Flat V)×(J→ℝ) := (F x,0)
    have hA₀ : Measurable A₀ := hF.prodMk measurable_const
    have hmR : Measurable R := (measurable_rawAt P.val C μ g e hδ hE n 1).comp hA₀
    have hmA : Measurable A := (measurable_calEntropy P.val C B μ g n).comp hF
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hmR.sub hmA).abs measurable_const)).mpr
    filter_upwards [normalized_nonnegative_ae s p H] with v hv
    let st := embedState v.val
    have hv₀ : ∀ i,0≤(st i).1 := hv
    have hv' := embedded_validSlope v.val
    have hslope (i : I) : |(st i).2|≤1 := by
      rw [hv' i,←Real.exp_zero,Real.exp_le_exp]
      exact neg_nonpos.mpr (hv₀ i)
    filter_upwards [original_calendar_center_entropy_close P.val C B P.property μ g b s hMaps e σ hde hs hs₀ hδ hD hE n st hv' hv₀] with c hc
    change |rawAt P.val C μ g e hδ hE n 1 (st,c) 0-calEntropy P.val C B μ g n st c|≤_
    rw [rawAt,raw_unit_eq_center P.val C μ g e hδ hE B P.property n (st,c) hslope,abs_sub_comm]
    exact hc
  have he : (∫ x,A x ∂Q)=steadyEntropy P.val C B μ g s p H n := by
    rw [integral_prod _ hA]
    rfl
  change |(∫ x,R x ∂Q)-_|≤_
  rw [←he,←integral_sub hR hA]
  apply abs_integral_le_integral_abs.trans
  have hh := integral_mono_ae (hR.sub hA).abs (integrable_const (centerCost J B)) hAE
  simpa only [integral_const,probReal_univ,one_smul] using hh

end MultiplicativeConvolutions.HaarUnitPrefixRate
