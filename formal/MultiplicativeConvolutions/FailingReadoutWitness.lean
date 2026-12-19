import MultiplicativeConvolutions.IntrinsicLineErasure
import MultiplicativeConvolutions.ErasureChainDimensions

/-! A low-rate readout has a strict residue, with the exact kernel codimension change and an eventual rational slope for the actual fine affine entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.FailingReadoutWitness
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


open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.StrictPrefixExtraPrecision
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock


open MultiplicativeConvolutions.OriginalAffineExtraPrecision
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.AffineJnContinuity
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.RightAssociatedExchange


open MultiplicativeConvolutions.PhysicalLineErasure


open Module
open MultiplicativeConvolutions.FiniteStrictDescent
open MultiplicativeConvolutions.ErasureChainDimensions
open MultiplicativeConvolutions.ErasureRank
open MultiplicativeConvolutions.IntrinsicLineErasure
open MultiplicativeConvolutions.NaturalAffineRate

set_option maxHeartbeats 1300000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem failing_readout_witness (P : J→I→ℝ) (r b₀ : ℝ) (hb : 0≤b₀)
    (hFail : intrinsic C μ g s e hδ hE p H P<r) :
    let D := intrinsic (J:=J) C μ g s e hδ hE p H
    ∃ l : ℕ,∃ T : J→I→ℝ,∃ q : ℚ,∃ N : ℕ,
      (l:ℝ)<r ∧ D T+(l:ℝ)=D P ∧ strict erase (fun z=>∃ j,0 < |z j|) D T ∧
      LinearMap.ker (matrixLinear P)≤LinearMap.ker (matrixLinear T) ∧
      finrank ℝ (LinearMap.ker (matrixLinear T))=finrank ℝ (LinearMap.ker (matrixLinear P))+l ∧
      finrank ℝ (LinearMap.range ((matrixLinear P).domRestrict (LinearMap.ker (matrixLinear T))))=l ∧
      (q:ℝ)<r-l ∧ ∀ n≥N,originalJn C μ g s e hδ hE p H T b₀ n≤q*(n:ℝ) := by
  intro D
  have hpos (A : J→I→ℝ) : 0≤D A := by
    obtain ⟨B,U,hU,_⟩ := exists_common_budget A C
    subst A
    exact (intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW U).2.2
  let valid (z : J→ℝ) := ∃ j,0 < |z j|
  have hLoss (A : J→I→ℝ) (z : J→ℝ) (hz : valid z) : D A-1≤D (erase A z) :=
    rate_line_erasure C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A z hz
  obtain ⟨l,T,hY,hS,hl,he⟩ := descent erase valid D hpos hLoss P
  have hKer (A Y : J→I→ℝ) (h : LinearMap.ker (matrixLinear A)=LinearMap.ker (matrixLinear Y)) : D A=D Y :=
    intrinsic_kernel_invariant C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A Y h
  have hK := (chain_dimensions D hKer hY).1
  obtain ⟨hK₁,hK₂⟩ := chain_kernel_dimensions D hKer hY
  have hF₀ : D P<r := hFail
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show D T<r-l by linarith only [he,hF₀])
  have hJ := affine_intercept_extra_precision C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax
    p hp hp1 hμ H hW T hS b₀ hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hJ.eventually (gt_mem_nhds hq))
  refine ⟨l,T,q,max 1 N,hl.trans_lt hF₀,he,hS,hK,hK₁,hK₂,hq',fun n hn=>?_⟩
  have hn₁ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  exact ((div_lt_iff₀ hn₁).mp (hN n (by omega))).le

end MultiplicativeConvolutions.FailingReadoutWitness
