import MultiplicativeConvolutions.ExtraPrecisionKernelTransfer
import MultiplicativeConvolutions.EuclideanKernelProjection

/-! Section 4 focus/small: every failing differential yields an actual kernel plane of the required dimension, a restricted-rank bound, and small fine entropy for its true orthogonal projection. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectionDeficitWitness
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


open MultiplicativeConvolutions.FailingReadoutWitness
open MultiplicativeConvolutions.MeanReadoutKernel


open MultiplicativeConvolutions.ExtraPrecisionKernelTransfer
open MultiplicativeConvolutions.EuclideanKernelProjection
set_option maxHeartbeats 1400000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem projection_deficit_witness (P : J→I→ℝ) (r b₀ : ℝ) (hb : 0≤b₀)
    (hFail : intrinsic C μ g s e hδ hE p H P<r) :
    ∃ l : ℕ,∃ V₀ : Submodule ℝ (I→ℝ),∃ q : ℚ,∃ N : ℕ,
      (l:ℝ)<r ∧ finrank ℝ V₀=finrank ℝ (LinearMap.ker (matrixLinear P))+l ∧
      finrank ℝ (LinearMap.range ((matrixLinear P).domRestrict V₀))=l ∧ (q:ℝ)<r-l ∧
      ∀ n≥N,originalJn C μ g s e hδ hE p H (orthMatrix V₀) b₀ n≤q*(n:ℝ) := by
  obtain ⟨l,T,q,N,hl,_,_,_,hV,hRank,hq,hN⟩ := failing_readout_witness C μ g s hs₀ e σ hde hs hδ hD hE b hMaps
    maxLetter hMax p hp hp1 hμ H hW P r b₀ hb hFail
  let V₀ := LinearMap.ker (matrixLinear T)
  obtain ⟨c,hc⟩ := originalJn_kernel_le C μ g s e hδ hD hE p hp hp1 H hW (orthMatrix V₀) T (orthMatrix_kernel V₀).ge
  obtain ⟨q',hqq,hq'⟩ := exists_rat_btwn hq
  have hGap : 0<(q':ℝ)-q := sub_pos.mpr hqq
  obtain ⟨N₁,h₁⟩ := exists_nat_ge (c/((q':ℝ)-q))
  refine ⟨l,V₀,q',max N N₁,hl,hV,hRank,hq',fun n hn=>?_⟩
  have hn₁ : N₁≤n := (le_max_right _ _).trans hn
  have hC : c≤(n:ℝ)*((q':ℝ)-q) := (div_le_iff₀ hGap).mp (h₁.trans (by exact_mod_cast hn₁))
  calc
    _ ≤ originalJn C μ g s e hδ hE p H T b₀ n+c := hc b₀ n
    _ ≤ (q:ℝ)*n+c := add_le_add (hN n ((le_max_left _ _).trans hn)) le_rfl
    _ ≤ (q':ℝ)*n := by linarith only [hC]

end MultiplicativeConvolutions.ProjectionDeficitWitness
