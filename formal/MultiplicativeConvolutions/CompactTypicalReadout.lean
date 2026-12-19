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

/-! A positive-mass set of failing full-rank differentials yields a single compact incidence with common l, rational q and starting depth N. The original source law is independent of the revealed-label process. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactTypicalReadout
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
set_option maxHeartbeats 1600000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_typical_readout {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K : Set Y) (hK : IsCompact K)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : ContinuousOn A K)
    (r : ℕ) (hr : 0<r) (hj : Fintype.card J=r) (hk : r≤Fintype.card I)
    (hId : (r:ℝ) < intrinsic C μ g s e hδ hE p H (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)))
    (hsub : ∀ l : Fin r,∃ α D : ℝ,0<α ∧ 0<D ∧ ∀ U : Submodule ℝ (EuclideanSpace ℝ I),l.val<finrank ℝ U →
      ∀ u,0<u→u<1→ν.real {x∈K | |opTest l.val ((A x).comp U.starProjection)|≤u}≤D*u^α) :
    ν {x∈K | intrinsic C μ g s e hδ hE p H (readMatrix (A x))≠r}=0 := by
  classical
  let l : Fin r := ⟨r-1,by omega⟩
  have hl : l.val+1=r := by change r-1+1=r;omega
  obtain ⟨α,D,hα,_,hD₀⟩ := hsub l
  have htop : l.val<finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ I)) := by
    rw [finrank_top,finrank_euclideanSpace];exact l.isLt.trans_le hk
  have hbad := bad_rank_null ν K A l.val (hj.trans hl.symm) α D hα
    (fun u hu hu'=>by simpa only [Submodule.starProjection_top,ContinuousLinearMap.comp_id] using hD₀ ⊤ htop u hu hu')
  let S : Set K := {x | rankN (A x.val)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x.val))<r}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm := hK.isClosed.measurableSet
  have hfail := compact_failure_null C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    (ν.comap ((↑) : K→Y)) univ S isCompact_univ (subset_univ _) (fun x : K=>A x.val) hA.restrict r hId
    (fun _ hx=>hx.1) (fun _ hx=>hx.2) (fun i=>by
      obtain ⟨a,M,ha,hM,hw⟩ := hsub i
      refine ⟨a,M,ha,hM,fun U hU u hu hu'=>?_⟩
      rw [subtype_real ν hm (fun x=> |opTest i.val ((A x).comp U.starProjection)|≤u)]
      exact hw U hU u hu hu')
  change (ν.comap ((↑) : K→Y)) {x | rankN (A x.val)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x.val))<r}=0 at hfail
  rw [subtype_mass ν hm (fun x=>rankN (A x)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r)] at hfail
  refine measure_mono_null ?_ (measure_union_null hbad hfail)
  rintro x ⟨hx,hn⟩
  by_cases hfull : rankN (A x)=r
  · right;refine ⟨hx,hfull,lt_of_le_of_ne ?_ hn⟩
    simpa only [hj] using intrinsic_le_target_dimension C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW (readMatrix (A x))
  · left;exact ⟨hx,by rwa [hj]⟩

end MultiplicativeConvolutions.CompactTypicalReadout
