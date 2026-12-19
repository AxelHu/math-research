import MultiplicativeConvolutions.ProjectionDeficitWitness
import MultiplicativeConvolutions.CompactDeficitIncidence
import MultiplicativeConvolutions.ProjectionRestrictionRank

/-! A positive-mass set of failing full-rank differentials yields a single compact incidence with common l, rational q and starting depth N. The original source law is independent of the revealed-label process. -/
noncomputable section
namespace MultiplicativeConvolutions.PositiveDeficitIncidence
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

open MultiplicativeConvolutions.ProjectionDeficitWitness
open MultiplicativeConvolutions.CompactDeficitIncidence
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.ProjectionRestrictionRank

set_option maxHeartbeats 1500000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_positive_deficit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (K S : Set X) (hK : IsCompact K) (hSK : S⊆K) (hS : ν S≠0)
    (A : X→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : Continuous A)
    (r : ℕ) (b₀ : ℝ) (hb : 0≤b₀)
    (hFull : ∀ x∈S,rankN (A x)=r) (hFail : ∀ x∈S,intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r) :
    let J₀ (n : ℕ) (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) :=
      originalJn C μ g s e hδ hE p H (readMatrix T) b₀ n
    ∃ l : ℕ,∃ q : ℚ,∃ N : ℕ,l<r ∧ (q:ℝ)<r-l ∧
      let d := Fintype.card I-r+l
      let L := incidence K A J₀ (Fintype.card I-d) d l N (q:ℝ)
      IsCompact L ∧ IsCompact (Prod.fst '' L) ∧ ν (Prod.fst '' L)≠0 := by
  intro J₀
  let P (x : X) := readMatrix (A x)
  let Z := {t : ℕ×ℚ×ℕ // t.1<r ∧ (t.2.1:ℝ)<r-t.1}
  let L (t : Z) := incidence K A J₀ (Fintype.card I-(Fintype.card I-r+t.val.1)) (Fintype.card I-r+t.val.1) t.val.1 t.val.2.2 (t.val.2.1:ℝ)
  have cover (x : X) (hx : x∈S) : ∃ t : Z,x∈Prod.fst '' L t := by
    obtain ⟨l,V₀,q,N,hl,hV,hR,hq,hN⟩ := projection_deficit_witness C μ g s hs₀ e σ hde hs hδ hD hE b hMaps
      maxLetter hMax p hp hp1 hμ H hW (P x) r b₀ hb (hFail x hx)
    let t : Z := ⟨(l,q,N),(by exact_mod_cast hl),hq⟩
    have hDim := (matrixLinear (P x)).finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hDim
    have hRank : finrank ℝ (LinearMap.range (matrixLinear (P x)))=r := (rank_readMatrix _).trans (hFull x hx)
    have he : finrank ℝ V₀=Fintype.card I-r+l := by omega
    refine ⟨t,⟨(x,proj V₀),?_,rfl⟩⟩
    refine ⟨hSK hx,?_,?_,?_⟩
    · simpa only [t,he] using proj_mem V₀
    · rw [rank_complement_restriction]
      exact hR.le
    · intro n hn
      simpa only [J₀,readMatrix_proj] using hN n hn
  obtain ⟨t,ht⟩ := positive_countable_piece ν S hS (fun t=>Prod.fst '' L t) cover
  have hJ (n : ℕ) : Continuous (J₀ n) :=
    (continuous_originalJn (J:=I) C μ g s e hδ hD hE p hp hp1 H hW b₀ n).comp continuous_readMatrix
  have hc := compact_incidence K hK A hA J₀ hJ (Fintype.card I-(Fintype.card I-r+t.val.1))
    (Fintype.card I-r+t.val.1) t.val.1 t.val.2.2 (t.val.2.1:ℝ)
  exact ⟨t.val.1,t.val.2.1,t.val.2.2,t.property.1,t.property.2,hc,hc.image continuous_fst,ht⟩

end MultiplicativeConvolutions.PositiveDeficitIncidence
