import MultiplicativeConvolutions.OriginalAffineExtraPrecision
import MultiplicativeConvolutions.AffineJnContinuity
import MultiplicativeConvolutions.OriginalRateKernelInvariant

/-! Natural affine-prefix rate, its kernel invariance and the finite-n continuity needed for the incidence argument. -/
noncomputable section
namespace MultiplicativeConvolutions.NaturalAffineRate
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

theorem original_cube_origin :
    Measure.pi (fun _ : J=>unitShift)=Measure.pi (fun _ : J=>(volume : Measure ℝ).restrict (Ico 0 1)) := by
  simp only [unitShift,restrict_Ico_eq_restrict_Icc]

include hp hp1 hδ hD hW in
theorem continuous_originalJn (b₀ : ℝ) (n : ℕ) :
    Continuous (fun T : J→I→ℝ=>originalJn C μ g s e hδ hE p H T b₀ n) := by
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((physicalCalendarPair (V:=V) s x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  exact continuous_affineMean C μ g e hδ hE Q (physicalCalendarPair s) (measurable_physicalCalendarPair s) hPos
    (fun _ : J=>unitShift) n (Real.exp (b₀*n))

set_option maxHeartbeats 1200000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem intrinsic_kernel_invariant {K : Type*} [Fintype K] (P : J→I→ℝ) (R : K→I→ℝ)
    (hk : LinearMap.ker (matrixLinear P)=LinearMap.ker (matrixLinear R)) :
    intrinsic C μ g s e hδ hE p H P=intrinsic C μ g s e hδ hE p H R := by
  obtain ⟨B,A,hA,_⟩ := exists_common_budget P C
  obtain ⟨N,Y,hY,_⟩ := exists_common_budget R C
  subst P R
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  have h₁ := intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A
  have h₂ := intrinsic_original_rate C N μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW Y
  exact original_rates_equal_of_equal_kernel C μ g s p H W hW A.val Y.val B N A.property Y.property hk _ _ h₁.1 h₂.1

set_option maxHeartbeats 1400000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem natural_originalJn_rate (P : J→I→ℝ) :
    Tendsto (fun n : ℕ=>originalJn C μ g s e hδ hE p H P 0 n/(n:ℝ)) atTop
      (𝓝 (intrinsic C μ g s e hδ hE p H P)) := by
  obtain ⟨B,A,hA,_⟩ := exists_common_budget P C
  subst P
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  let S := Measure.pi (fun _ : J=>unitShift)
  let cost := Real.log (5^(Fintype.card J):ℕ)
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  have hCal : ∀ᵐ x ∂Q,supportedCalendar μ g (F x).2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=G) (ν:=calLaw μ g)).ae (supportedCalendar_ae μ g)
  have hr := (intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A).1
  apply normalize_comparison _ (fun n=>steadyEntropy A.val C B μ g s p H n) _ (cost+cost+centerCost J B)
    (hr.comp tendsto_natCast_atTop_atTop)
  intro ε hε
  refine ⟨0,fun n _=>?_⟩
  let R (u : J→ℝ) := rawMean A.val C μ g e hδ hE Q F n 1 (fun _=>u)
  let Z := shiftMean A.val C μ g e hδ hE Q F S n 1
  have hg (u : J→ℝ) : |R u-R 0|≤cost := by
    have hI (v : J→ℝ) := raw_integrable A.val C μ g e hδ hE Q F hF hPos n 1 (fun _=>v) measurable_const
    apply integral_abs_diff_le Q _ _ (hI u) (hI 0)
    apply Eventually.of_forall
    intro x
    let k := calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2
    let w := stoppedPrefixWeight μ g k (F x).2
    let X := translatedPrefixCenter A.val C (F x).1 n 0 (k:=k)
    have HH (u v : J→ℝ) := grid_comparison w (fun _=>ENNReal.toReal_nonneg)
      (stoppedPrefixWeight_sum μ g k (F x).2) X u v 1 1 zero_le_one zero_lt_one le_rfl
    change |FiniteReportEntropy.H w (fun v=>shiftedIndex 1 u (X v))-FiniteReportEntropy.H w (fun v=>shiftedIndex 1 0 (X v))|≤Real.log (5^(Fintype.card J):ℕ)
    exact abs_sub_le_iff.mpr ⟨by linarith only [HH u 0],by linarith only [HH 0 u]⟩
  have hz : |Z-R 0|≤cost := shiftMean_close A.val C μ g e hδ hE Q F hF hPos S n 1 (R 0) cost hg
  have hc : |affineMean A.val C μ g e hδ hE Q F S n 1-Z|≤cost :=
    affineMean_close A.val C μ g e hδ hE Q F hF hPos S n 1 zero_lt_one s b σ hs hMaps hCal
  have hh : |R 0-steadyEntropy A.val C B μ g s p H n|≤centerCost J B :=
    actual_unit_prefix_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW A n
  simp only [originalJn,zero_mul,Real.exp_zero]
  exact ((abs_sub_le _ Z _).trans (add_le_add hc ((abs_sub_le _ (R 0) _).trans (add_le_add hz hh)))).trans
    (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n : 0≤(n:ℝ))])

end MultiplicativeConvolutions.NaturalAffineRate
