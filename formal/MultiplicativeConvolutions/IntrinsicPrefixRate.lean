import MultiplicativeConvolutions.HaarUnitPrefixRate
import MultiplicativeConvolutions.AveragedPrefixPrecision

/-! The unclipped unit prefix defines the rate on ALL readouts, independently of any coefficient budget. On bounded readouts it is the stationary rate and is lower semicontinuous. -/
noncomputable section
namespace MultiplicativeConvolutions.IntrinsicPrefixRate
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

open MultiplicativeConvolutions.HaarUnitPrefixRate
open MultiplicativeConvolutions.AveragedPrefixPrecision

def intrinsic (P : J→I→ℝ) : ℝ := limUnder atTop (fun n : ℕ=>
  rawMean P C μ g e hδ hE ((normalized s p H).prod (calLaw μ g))
    (physicalCalendarPair (V:=V) s) n 1 (fun _=>0)/(n:ℝ))

set_option maxHeartbeats 1500000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem intrinsic_original_rate (P : Budget (J:=J) C B) :
    let D := intrinsic C μ g s e hδ hE p H P.val
    Tendsto (fun t : ℝ=>steadyEntropy P.val C B μ g s p H t/t) atTop (𝓝 D) ∧
      (∀ n : ℕ,0<n→(steadyEntropy P.val C B μ g s p H n-blockCost J B)/(n:ℝ)≤D) ∧ 0≤D := by
  intro D
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p
    (fun i j=>(hp i j).le) hp1 hδ hD hW H
  obtain ⟨d,hd,hc,_⟩ := original_haar_entropy_rate P.val C B μ g s p H e σ hde hs hs₀ hδ hD hE
    (fun i j=>(hp i j).le) hp1 hμ W hW P.property b hMaps
  have hi : Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 d) :=
    hd.comp tendsto_natCast_atTop_atTop
  let raw (n : ℕ) := rawMean P.val C μ g e hδ hE ((normalized s p H).prod (calLaw μ g))
    (physicalCalendarPair (V:=V) s) n 1 (fun _=>0)
  have hR : Tendsto (fun n=>raw n/(n:ℝ)) atTop (𝓝 d) := by
    apply normalize_comparison raw (fun n=>steadyEntropy P.val C B μ g s p H n) d (centerCost J B) hi
    intro ε hε
    refine ⟨0,fun n _=>?_⟩
    have h := actual_unit_prefix_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW P n
    exact h.trans (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
  have heq : D=d := hR.limUnder_eq
  rw [heq]
  refine ⟨hd,hc,ge_of_tendsto hi (Eventually.of_forall fun n=>?_ )⟩
  exact div_nonneg (steadyEntropy_band P.val C B μ g s p H n).1 (Nat.cast_nonneg _)

set_option maxHeartbeats 1000000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem intrinsic_lowerSemicontinuous :
    LowerSemicontinuous (fun P : Budget (J:=J) C B=>intrinsic C μ g s e hδ hE p H P.val) := by
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p
    (fun i j=>(hp i j).le) hp1 hδ hD hW H
  have H₀ := intrinsic_original_rate (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  exact lowerSemicontinuous_original_rate_on_budget C μ g s p H W hW B _
    (fun P => (H₀ P).1.comp tendsto_natCast_atTop_atTop) (fun n hn P=>(H₀ P).2.1 n hn)

end MultiplicativeConvolutions.IntrinsicPrefixRate
