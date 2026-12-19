import MultiplicativeConvolutions.CompactTypicalReadout
import MultiplicativeConvolutions.OriginalHighPlaneSublevel
import MultiplicativeConvolutions.AnalyticActualDifferential
import MultiplicativeConvolutions.SourceClockBounds
import MultiplicativeConvolutions.OriginalSourceSupport
import MultiplicativeConvolutions.SublevelEntropyContradiction
import MultiplicativeConvolutions.SublevelZeroRank
import MultiplicativeConvolutions.CompactSubtypeTransfer
import MultiplicativeConvolutions.IntrinsicDimensionUpper
import MultiplicativeConvolutions.EntropyForcesHighTube
import MultiplicativeConvolutions.CommonAnalyticScale
import MultiplicativeConvolutions.IncidenceTubeMeasure
import MultiplicativeConvolutions.IncidenceEntropyReduction
import MultiplicativeConvolutions.IntegratedPlaneRestoration
import MultiplicativeConvolutions.WordTailError
import MultiplicativeConvolutions.OriginalJointIncidenceLaw
import MultiplicativeConvolutions.AveragedFineLabelDecoder
import MultiplicativeConvolutions.CompactIncidenceLaw
import MultiplicativeConvolutions.PositiveDeficitIncidence
import MultiplicativeConvolutions.ProjectionDeficitWitness
import MultiplicativeConvolutions.CompactDeficitIncidence
import MultiplicativeConvolutions.ProjectionRestrictionRank

/-! Section 4: full entropy for almost every actual differential. Only the original independently sampled source and revealed-label data are supplied. All analytic sublevel, rank, compact-selection and exceptional-set estimates are derived in the proof. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalTypicalDifferential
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
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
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

open MultiplicativeConvolutions.ProjectionDeficitWitness
open MultiplicativeConvolutions.CompactDeficitIncidence
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.ProjectionRestrictionRank


open MultiplicativeConvolutions.AveragedFineLabelDecoder
open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.MaximalIncidenceTube
open MultiplicativeConvolutions.ConditionalDecoderAverage
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.ActualPhysicalStationarity
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel


open MultiplicativeConvolutions.IntegratedPlaneRestoration
open MultiplicativeConvolutions.UniformPlaneRestoration
open MultiplicativeConvolutions.IncidenceEntropyReduction
open MultiplicativeConvolutions.WordTailError
open scoped InnerProductSpace


open MultiplicativeConvolutions.EntropyForcesHighTube
open MultiplicativeConvolutions.CommonAnalyticScale
open MultiplicativeConvolutions.IncidenceTubeMeasure
open MultiplicativeConvolutions.EuclideanRankTest

open MultiplicativeConvolutions.SublevelEntropyContradiction
open MultiplicativeConvolutions.SublevelZeroRank
open MultiplicativeConvolutions.CompactSubtypeTransfer
open MultiplicativeConvolutions.IntrinsicDimensionUpper
open MultiplicativeConvolutions.CompactTypicalReadout
open MultiplicativeConvolutions.OriginalHighPlaneSublevel
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.OriginalSourceSupport
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CodedPolynomialExclusions
set_option maxHeartbeats 1800000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem typical_differential {m₀ : I→ℕ} [∀ i,NeZero (m₀ i)] (E₀ : I→Set ℝ) (S : ∀ i,CodingData (E₀ i) (m₀ i))
    (ρ : ∀ i,Measure (Fin (m₀ i))) [∀ i,IsProbabilityMeasure (ρ i)] (hw₀ : ∀ i j,0<ρ i {j})
    (b₀ s₀ : ∀ i,Fin (m₀ i)→ℝ) (hS : ∀ i j z,((S i).S j).map z=b₀ i j+s₀ i j*z)
    (hs₀' : ∀ i j,0 < abs (s₀ i j) ∧ abs (s₀ i j)<1) (hn : ∀ i,(rawLaw (S i) (ρ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→J→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (r : ℕ) (hr : 0<r) (hj : Fintype.card J=r) (hk : r≤Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,
      finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min r (finrank ℝ U))
    (hId : (r:ℝ) < intrinsic C μ g s e hδ hE p H (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I))) :
    ∀ᵐ x ∂(Measure.pi (fun i=>rawLaw (S i) (ρ i))),x∈Ω→
      intrinsic C μ g s e hδ hE p H (readMatrix (actual F x))=r := by
  classical
  let ν := Measure.pi (fun i=>rawLaw (S i) (ρ i))
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>rawLaw (S i) (ρ i))))
  have hi (i) : (centeredLaw (S i) (ρ i)).support.Infinite :=
    centered_infinite_of_original (S i) (ρ i) (b₀ i) (s₀ i) (hS i) (hw₀ i) (hs₀' i) (hn i)
  obtain ⟨a,B₀,ha,hB₀,hmin,hmax⟩ := SourceClockBounds.bounds s₀ hs₀'
  have hglobal := open_null_of_compact_null ν hΩ (fun x=>intrinsic C μ g s e hδ hE p H (readMatrix (actual F x))≠r)
    (fun K hK hKΩ=>by
      apply compact_typical_readout C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
        ν K hK (actual F) ((actual_continuousOn F hF).mono hKΩ) r hr hj hk hId
      intro l
      apply original_high_plane_sublevel E₀ S ρ hi b₀ s₀ hS (fun i j=>(hs₀' i j).1)
        ha hmin hB₀ hmax hΩ hcΩ hK hKΩ (actual F) (actual_analytic_entries F hF) l.val (l.isLt.trans_le hk)
      intro U hU
      obtain ⟨x,hx,he⟩ := hRank U
      exact ⟨x,hx,he.symm ▸ lt_min l.isLt hU⟩)
  rw [ae_iff]
  simpa only [Classical.not_imp] using hglobal
end MultiplicativeConvolutions.OriginalTypicalDifferential
