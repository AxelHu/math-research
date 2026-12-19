import MultiplicativeConvolutions.NaturalAffineRate
import MultiplicativeConvolutions.PhysicalLineErasure

/-! Intrinsic rate loss under one line erasure is at most one, without assuming strictness. A failure of strictness therefore gives an exact unit drop. -/
noncomputable section
namespace MultiplicativeConvolutions.IntrinsicLineErasure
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

set_option maxHeartbeats 800000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem intrinsic_raw_rate (P : J→I→ℝ) :
    let Q := (normalized s p H).prod (calLaw μ g)
    let F := physicalCalendarPair (V:=V) s
    Tendsto (fun n : ℕ=>rawMean P C μ g e hδ hE Q F n 1 (fun _=>0)/(n:ℝ)) atTop
      (𝓝 (intrinsic C μ g s e hδ hE p H P)) := by
  intro Q F
  obtain ⟨B,A,hA,_⟩ := exists_common_budget P C
  subst P
  have hh := (intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A).1
  apply normalize_comparison _ _ _ (centerCost J B) (hh.comp tendsto_natCast_atTop_atTop)
  intro ε hε
  refine ⟨0,fun n _=>?_⟩
  have h := actual_unit_prefix_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW A n
  exact h.trans (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))

set_option maxHeartbeats 1400000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem rate_line_erasure (P : J→I→ℝ) (z : J→ℝ) (hz : ∃ j,0 < |z j|) :
    intrinsic C μ g s e hδ hE p H P-1 ≤ intrinsic C μ g s e hδ hE p H (projectedObservation P (transverse z)) := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨B,A,hA,_⟩ := exists_common_budget P C
  subst P
  let f (j : J) := 1+2*|z j/z k|
  obtain ⟨M,hM⟩ := exists_nat_ge (∑ j,f j)
  have hm (j : J) : f j≤M := (Finset.single_le_sum (fun l _=>show 0≤f l by dsimp [f];positivity)
    (Finset.mem_univ j)).trans hM
  let K := Real.log (4*(B:ℝ)+3)+Real.log ((2*(M+1)+1)^(Fintype.card J):ℕ)
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  let T := projectedObservation A.val (transverse z)
  let r (P : J→I→ℝ) (n : ℕ) := rawMean P C μ g e hδ hE Q F n 1 (fun _=>0)
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  have hSlope : ∀ᵐ x ∂Q,∀ i,|((F x).1 i).2|≤1 := hPos.mono fun x hx i=>by
    rw [show |((F x).1 i).2|=Real.exp (-((F x).1 i).1) from embedded_validSlope x.1.val i]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i))
  have hBound (n : ℕ) : r A.val n≤r T n+n+K := by
    let L (P : J→I→ℝ) (x : clockGroup s×Flat V) := rawAt P C μ g e hδ hE n 1 (F x) 0
    have hi (P : J→I→ℝ) : Integrable (L P) Q := raw_integrable P C μ g e hδ hE Q F hF hPos n 1 _ measurable_const
    have hE₀ : ∀ᵐ x ∂Q,L A.val x≤L T x+((n:ℝ)+K) := hSlope.mono fun x hx=>by
      have h := rawAt_line_erasure A.val C μ g e hδ hE B A.property z k (abs_pos.mp hk) M hm n (Nat.cast_nonneg _) (F x) hx
      simpa only [L,T,K,add_assoc] using h
    have hh := integral_mono_ae (hi A.val) ((hi T).add (integrable_const ((n:ℝ)+K))) hE₀
    change (∫ x,L A.val x ∂Q)≤∫ x,L T x+((n:ℝ)+K) ∂Q at hh
    rw [integral_add (hi T) (integrable_const _),integral_const,probReal_univ,one_smul] at hh
    simpa only [r,rawMean,L,add_assoc] using hh
  have hL := intrinsic_raw_rate C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW A.val
  have hR := intrinsic_raw_rate C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW T
  have hc : Tendsto (fun n : ℕ=>K/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hR' : Tendsto (fun n : ℕ=>r T n/(n:ℝ)+1+K/(n:ℝ)) atTop (𝓝 (intrinsic C μ g s e hδ hE p H T+1)) := by
    simpa only [add_zero] using (hR.add_const 1).add hc
  apply sub_le_iff_le_add.mpr
  apply le_of_tendsto_of_tendsto hL hR'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh := div_le_div_of_nonneg_right (hBound n) hn'.le
  simpa only [add_div,div_self hn'.ne'] using hh

end MultiplicativeConvolutions.IntrinsicLineErasure
