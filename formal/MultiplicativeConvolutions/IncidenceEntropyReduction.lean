import MultiplicativeConvolutions.OriginalJointIncidenceLaw
import MultiplicativeConvolutions.AveragedFineLabelDecoder
import MultiplicativeConvolutions.CompactIncidenceLaw
import MultiplicativeConvolutions.PositiveDeficitIncidence
import MultiplicativeConvolutions.ProjectionDeficitWitness
import MultiplicativeConvolutions.CompactDeficitIncidence
import MultiplicativeConvolutions.ProjectionRestrictionRank

/-! A positive-mass set of failing full-rank differentials yields a single compact incidence with common l, rational q and starting depth N. The original source law is independent of the revealed-label process. -/
noncomputable section
namespace MultiplicativeConvolutions.IncidenceEntropyReduction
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

set_option maxHeartbeats 1300000 in
include hδ hD hE hp hp1 hW in
theorem originalJn_tube (Y : Type*) [MeasurableSpace Y]
    (lam : Measure (Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I))) [IsProbabilityMeasure lam]
    (A₀ B₀ : ℝ) (hAB : A₀≤B₀) :
    ∀ᶠ n : ℕ in atTop,∃ U : Submodule ℝ (EuclideanSpace ℝ I),
      let a (d : ℕ) := A₀-2*(d:ℝ)
      let u := Real.exp (-a (finrank ℝ U)*n)
      qualifies lam a (pairBeta m δ hδ) n U ∧
      originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n≤
       (∫ z,originalJn C μ g s e hδ hE p H (readMatrix z.2) B₀ n
         ∂condition lam (tube U u))+Real.log (5^(Fintype.card I):ℕ)+wordBudget m δ n*Real.exp (-(n:ℝ)) := by
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  let S := Measure.pi (fun _ : I=>unitShift)
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  have hSlope : ∀ᵐ x ∂Q,∀ i,|((F x).1 i).2|≤1 := hPos.mono fun x hx i=>by
    rw [show |((F x).1 i).2|=Real.exp (-((F x).1 i).1) from embedded_validSlope x.1.val i]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i))
  have hall := conditioned_affine_mean C μ g e hδ hE Q F (measurable_physicalCalendarPair s) hPos hSlope S lam A₀ B₀ hAB
  simpa only [originalJn,zero_mul,Real.exp_zero] using hall

set_option maxHeartbeats 1600000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem deficit_tube_reduction {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K S : Set Y) (hK : IsCompact K) (hSK : S⊆K) (hS : ν S≠0)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : Continuous A)
    (r : ℕ) (a₀ b₀ : ℝ) (hb : 0≤b₀) (hab : a₀≤b₀)
    (hFull : ∀ x∈S,rankN (A x)=r) (hFail : ∀ x∈S,intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r) :
    let J₀ (n : ℕ) (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) :=
      originalJn C μ g s e hδ hE p H (readMatrix T) b₀ n
    ∃ l : ℕ,∃ q : ℚ,∃ N : ℕ,l<r ∧ (q:ℝ)<r-l ∧
      let d := Fintype.card I-r+l
      let L := incidence K A J₀ (Fintype.card I-d) d l N (q:ℝ)
      let Z := Prod.fst '' L
      ∃ lam : Measure (Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)),IsProbabilityMeasure lam ∧
        (∀ᵐ z ∂lam,z∈L) ∧ lam.map Prod.fst=(ν Z)⁻¹ • ν.restrict Z ∧ ν Z≠0 ∧
        ∀ᶠ n : ℕ in atTop,∃ U : Submodule ℝ (EuclideanSpace ℝ I),
           qualifies lam (fun d=>(a₀-2*(d:ℝ))) (pairBeta m δ hδ) n U ∧
           originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n≤
              q*n+Real.log (5^(Fintype.card I):ℕ)+wordBudget m δ n*Real.exp (-(n:ℝ)) := by
  intro J₀
  obtain ⟨l,q,N,hl,hq,hL,hZ,hpos,_,lam,_,_,hPr,hcar,hmar,_⟩ :=
    OriginalJointIncidenceLaw.selected_positive_deficit C μ g s hs₀ e σ hde hs hδ hD hE b hMaps
      maxLetter hMax p hp hp1 hμ H hW ν K S hK hSK hS A hA r b₀ hb hFull hFail
  letI : IsProbabilityMeasure lam := hPr
  refine ⟨l,q,N,hl,hq,lam,hPr,hcar,hmar,hpos,?_⟩
  filter_upwards [originalJn_tube C μ g s e hδ hD hE p hp hp1 H hW Y lam a₀ b₀ hab,eventually_ge_atTop N] with n hn hN
  obtain ⟨U,hU,hE₀⟩ := hn
  let T := tube (X:=Y) U (Real.exp (-(a₀-2*(finrank ℝ U:ℝ))*n))
  let η := condition lam T
  haveI : IsProbabilityMeasure η := condition_probability lam T ((Real.exp_pos _).trans_le hU)
  have hh : ∀ᵐ z ∂η,J₀ n z.2≤q*n := Measure.ae_smul_measure (ae_restrict_of_ae (hcar.mono fun z hz=>hz.2.2.2 n hN)) _
  have nonneg (T₀ : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) : 0≤J₀ n T₀ := by
    apply integral_nonneg;intro x
    unfold AffinePrefixReport.affineAt AffineInterceptGrid.affineRaw
    exact (ReportRegularity.report_band _ (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g _ _) _).1
  have hm : Measurable (fun z : Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)=>J₀ n z.2) :=
    ((continuous_originalJn (J:=I) C μ g s e hδ hD hE p hp hp1 H hW b₀ n).comp continuous_readMatrix).measurable.comp measurable_snd
  have hi : Integrable (fun z=>J₀ n z.2) η := Integrable.of_bound hm.aestronglyMeasurable (q*n)
    (hh.mono fun z hz=>(Real.norm_of_nonneg (nonneg z.2)).le.trans hz)
  have H₀ := integral_mono_ae hi (integrable_const _) hh
  simp only [integral_const,probReal_univ,one_smul] at H₀
  exact ⟨U,hU,hE₀.trans (add_le_add (add_le_add H₀ le_rfl) le_rfl)⟩

end MultiplicativeConvolutions.IncidenceEntropyReduction
