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

/-! A positive-mass set of failing full-rank differentials yields a single compact incidence with common l, rational q and starting depth N. The original source law is independent of the revealed-label process. -/
noncomputable section
namespace MultiplicativeConvolutions.SublevelEntropyContradiction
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

set_option maxHeartbeats 1600000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_failure_null {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K S : Set Y) (hK : IsCompact K) (hSK : S⊆K)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : Continuous A) (r : ℕ)
    (hId : (r:ℝ) < intrinsic C μ g s e hδ hE p H (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)))
    (hFull : ∀ x∈S,rankN (A x)=r) (hFail : ∀ x∈S,intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r)
    (hsub : ∀ l : Fin r,∃ α D : ℝ,0<α ∧ 0<D ∧ ∀ U : Submodule ℝ (EuclideanSpace ℝ I),l.val<finrank ℝ U →
      ∀ u,0<u→u<1→ν.real {x∈K | |opTest l.val ((A x).comp U.starProjection)|≤u}≤D*u^α) : ν S=0 := by
  by_contra hS
  choose α D hα hD₀ Hsub using hsub
  let β := pairBeta m δ hδ
  have hβ : 0<β := pairBeta_pos m δ hδ
  obtain ⟨A₀,hA₀,hscale⟩ := common_scale r (Fintype.card I) β hβ.le α hα
  obtain ⟨l,q,N,hl,hq,lam,hPr,hcar,hmar,hpos,htube⟩ := entropy_forces_high_tube C μ g s hs₀ e σ hde hs hδ hD hE b hMaps
    maxLetter hMax p hp hp1 hμ H hW ν K S hK hSK hS A hA r A₀ (A₀+2) (by positivity) (by linarith) hId hFull hFail
  letI : IsProbabilityMeasure lam := hPr
  let j : Fin r := ⟨l,hl⟩
  have hno := no_high_tube ν K _ hK A hA.continuousOn _ _ _ l N q β A₀ hβ.le lam hcar hmar
    (α j) (D j) (hα j) (hD₀ j) (hscale j) (Hsub j)
  obtain ⟨n,⟨U,hU,hu⟩,hn⟩ := (htube.and hno).exists
  exact hn U hU hu

end MultiplicativeConvolutions.SublevelEntropyContradiction
