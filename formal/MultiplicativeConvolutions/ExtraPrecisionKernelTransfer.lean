import MultiplicativeConvolutions.FailingReadoutWitness
import MultiplicativeConvolutions.MeanReadoutKernel

/-! Transfer fine-entropy limits and the eventual deficit to any observation with the terminal kernel, including orthogonal projections with other output dimensions. -/
noncomputable section
namespace MultiplicativeConvolutions.ExtraPrecisionKernelTransfer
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

include hp hp1 hδ hD hW in
theorem originalJn_kernel_le {K : Type*} [Fintype K] (A : J→I→ℝ) (T : K→I→ℝ)
    (hk : LinearMap.ker (matrixLinear T)≤LinearMap.ker (matrixLinear A)) :
    ∃ c : ℝ,∀ (b₀ : ℝ) (n : ℕ),originalJn C μ g s e hδ hE p H A b₀ n≤originalJn C μ g s e hδ hE p H T b₀ n+c := by
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  obtain ⟨c,hc⟩ := kernel_mean_le C μ g e hδ hE Q F (measurable_physicalCalendarPair s) hPos A T hk
  exact ⟨c,fun b₀ n=>hc (Measure.pi (fun _ : J=>unitShift)) (Measure.pi (fun _ : K=>unitShift)) n (Real.exp (b₀*n))⟩

include hp hp1 hδ hD hW in
theorem originalJn_transfer {K : Type*} [Fintype K] (A : J→I→ℝ) (T : K→I→ℝ)
    (hk : LinearMap.ker (matrixLinear T)=LinearMap.ker (matrixLinear A)) (r b₀ : ℝ)
    (ht : Tendsto (fun n : ℕ=>originalJn C μ g s e hδ hE p H A b₀ n/(n:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ=>originalJn C μ g s e hδ hE p H T b₀ n/(n:ℝ)) atTop (𝓝 r) := by
  obtain ⟨c,hc⟩ := originalJn_kernel_le C μ g s e hδ hD hE p hp hp1 H hW A T hk.le
  obtain ⟨d,hd⟩ := originalJn_kernel_le C μ g s e hδ hD hE p hp hp1 H hW T A hk.ge
  apply normalize_comparison _ _ _ (max c d) ht
  intro ε hε
  refine ⟨0,fun n _=>?_⟩
  have hq := abs_sub_le_iff.mpr (show _ ∧ _ from
    ⟨(sub_le_iff_le_add.mpr (by simpa only [add_comm] using hd b₀ n)).trans (le_max_right c d),
     (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hc b₀ n)).trans (le_max_left c d)⟩)
  exact hq.trans (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))

end MultiplicativeConvolutions.ExtraPrecisionKernelTransfer
