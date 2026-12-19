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
namespace MultiplicativeConvolutions.EntropyForcesHighTube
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

set_option maxHeartbeats 1100000 in
include hδ hD hE hp hp1 hW in
theorem restore_originalJn (U : Submodule ℝ (EuclideanSpace ℝ I)) (n : ℕ) :
    originalJn C μ g s e hδ hE p H (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)) 0 n ≤
      originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n+(finrank ℝ U:ℝ)*n+restoreCost C := by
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
  simpa only [originalJn,zero_mul,Real.exp_zero] using restore_affine_mean C μ g e hδ hE Q F
    (measurable_physicalCalendarPair s) hPos hSlope S U n (Nat.cast_nonneg _)

set_option maxHeartbeats 1800000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem entropy_forces_high_tube {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K S : Set Y) (hK : IsCompact K) (hSK : S⊆K) (hS : ν S≠0)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : Continuous A)
    (r : ℕ) (a₀ b₀ : ℝ) (hb : 0≤b₀) (hab : a₀≤b₀)
    (hId : (r:ℝ) < intrinsic C μ g s e hδ hE p H (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)))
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
          l<finrank ℝ U ∧ qualifies lam (fun d=>(a₀-2*(d:ℝ))) (pairBeta m δ hδ) n U := by
  intro J₀
  obtain ⟨l,q,N,hl,hq,lam,hPr,hcar,hmar,hpos,hbad⟩ := deficit_tube_reduction C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    ν K S hK hSK hS A hA r a₀ b₀ hb hab hFull hFail
  let P := readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)
  let D := intrinsic C μ g s e hδ hE p H P
  let Z (n : ℕ) := originalJn C μ g s e hδ hE p H P 0 n
  let M := Real.log (5^(Fintype.card I):ℕ)+restoreCost C
  have hRate := natural_originalJn_rate C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW P
  have hM : Tendsto (fun n : ℕ=>M/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hRate' : Tendsto (fun n : ℕ=>Z n/n-wordBudget m δ n*Real.exp (-(n:ℝ))/n-M/n) atTop (𝓝 D) := by
    simpa only [sub_zero] using (hRate.sub (wordTail_negligible m δ hδ)).sub hM
  have hgap : (q:ℝ)+l<D := by change _ < intrinsic C μ g s e hδ hE p H P;linarith only [hq,hId]
  refine ⟨l,q,N,hl,hq,lam,hPr,hcar,hmar,hpos,?_⟩
  filter_upwards [hbad,hRate'.eventually (lt_mem_nhds hgap),eventually_ge_atTop 1] with n hn hgt hn₁
  obtain ⟨U,hU,hS⟩ := hn
  refine ⟨U,?_,hU⟩
  by_contra! hsmall
  have hrestore := restore_originalJn C μ g s e hδ hD hE p hp hp1 H hW U n
  have hdim : (finrank ℝ U:ℝ)*n≤(l:ℝ)*n := mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Nat.cast_nonneg _)
  have hup : Z n≤(q+l)*n+wordBudget m δ n*Real.exp (-(n:ℝ))+M := by
    dsimp only [Z,P,M];linarith only [hrestore,hS,hdim]
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n from hn₁)
  have hgt' : ((q:ℝ)+l)*n<Z n-wordBudget m δ n*Real.exp (-(n:ℝ))-M := by
    apply (lt_div_iff₀ hn0).mp
    simpa only [sub_div] using hgt
  linarith only [hup,hgt']

end MultiplicativeConvolutions.EntropyForcesHighTube
