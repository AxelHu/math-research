import MultiplicativeConvolutions.IntrinsicPrefixRate
import MultiplicativeConvolutions.CommonTransverseBudget
import MultiplicativeConvolutions.RemoveGridTags
import MultiplicativeConvolutions.OriginalTaggedTelescope

/-! Section 3: the untagged stopped prefix at exponential extra precision, with independent uniform origin, has the original stationary entropy rate. -/
noncomputable section
namespace MultiplicativeConvolutions.StrictPrefixExtraPrecision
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
open MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.CommonTransverseBudget
open MultiplicativeConvolutions.OriginalTaggedTelescope
open MultiplicativeConvolutions.RemoveGridTags

/-- The conditional Shannon entropy averaged over the Haar state, the original
calendar, and the independent uniform origin of the output grid. -/
def Jn (P : J→I→ℝ) (b₀ : ℝ) (n : ℕ) : ℝ :=
  shiftMean P C μ g e hδ hE ((normalized s p H).prod (calLaw μ g))
    (physicalCalendarPair (V:=V) s) (Measure.pi (fun _ : J=>unitShift)) n (Real.exp (b₀*n))

set_option maxHeartbeats 2300000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem original_extra_precision (P : J→I→ℝ)
    (hStrict : ∀ z : J→ℝ,(∃ j,0 < |z j|)→ intrinsic C μ g s e hδ hE p H P-1 <
      intrinsic C μ g s e hδ hE p H (projectedObservation P (transverse z)))
    (b₀ : ℝ) (hb : 0≤b₀) :
    Tendsto (fun n : ℕ=>Jn C μ g s e hδ hE p H P b₀ n/(n:ℝ)) atTop
      (𝓝 (intrinsic C μ g s e hδ hE p H P)) := by
  obtain ⟨B,A,hA,hT⟩ := exists_common_budget P C
  subst P
  let D (R : Budget (J:=J) C B) := intrinsic C μ g s e hδ hE p H R.val
  have rate := intrinsic_original_rate (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  have hNat (R : Budget (J:=J) C B) : Tendsto (fun n : ℕ=>steadyEntropy R.val C B μ g s p H n/(n:ℝ))
      atTop (𝓝 (D R)) := (rate R).1.comp tendsto_natCast_atTop_atTop
  have hS : CompactStrictReadout.strictReadout C B A D := by
    intro z hz R hR
    simpa only [D,hR] using hStrict z hz
  have hLC : LowerSemicontinuous D := intrinsic_lowerSemicontinuous C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  let Q := (normalized s p H).prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=normalized s p H) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  have hK : 0≤b₀/Real.log 2+1 := by positivity
  have hTag := strict_tagged_telescope C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax
    p hp hp1 hμ H hW D hLC hNat A (rate A).1 (rate A).2.2 hS hT (b₀/Real.log 2+1) hK
  have hD' := raw_extra_precision_difference A.val C μ g e hδ hE Q F hF hPos b₀ hb hTag
  apply normalize_comparison _ (fun n=>steadyEntropy A.val C B μ g s p H n) (D A) (centerCost J B) (hNat A)
  intro ε hε
  obtain ⟨N,hN⟩ := hD' ε hε
  refine ⟨N,fun n hn=>?_⟩
  let X := rawMean A.val C μ g e hδ hE Q F n 1 (fun _=>0)
  have hx : |Jn C μ g s e hδ hE p H A.val b₀ n-X|≤ε*(n:ℝ) :=
    shiftMean_close A.val C μ g e hδ hE Q F hF hPos (Measure.pi (fun _ : J=>unitShift)) n _ X _ <|
      fun u=>hN n hn (fun _=>u) (fun _=>0) measurable_const measurable_const
  have hy : |X-steadyEntropy A.val C B μ g s p H n|≤centerCost J B :=
    actual_unit_prefix_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW A n
  exact (abs_sub_le _ X _).trans (add_le_add hx hy)

end MultiplicativeConvolutions.StrictPrefixExtraPrecision
