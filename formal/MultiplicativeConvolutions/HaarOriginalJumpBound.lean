import MultiplicativeConvolutions.HaarUniformDisplacementExclusion
import MultiplicativeConvolutions.HaarCalendarJumpScore
import MultiplicativeConvolutions.HaarShiftWindowSelection
import MultiplicativeConvolutions.AverageConditionalJumpProbability
import MultiplicativeConvolutions.JumpShiftResolution

/-! The original §3 jump estimate after Haar and calendar averaging.
The same time window can then be used for any measurable prefix coupling. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarOriginalJumpBound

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

set_option maxHeartbeats 2600000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_haar_jump_bound
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hGap : ∀ R∈K,D P-1<D R)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) (M T₀ : ℕ) (hT₀ : (3:ℝ)≤(T₀:ℝ)*d)
    (hAnn : ∀ z∈boxAnnulus (J:=J) d M,∃ R∈K,R.val=projectedObservation P.val (transverse z)) :
    ∃ N q : ℕ,1<N ∧ 0<q ∧ ∃ a : ℝ,0<a ∧
      ∀ (τ t : ℝ),0≤τ→Real.log N≤t→
        let Q := (normalized s p H).prod (calLaw μ g)
        let b₀ := Real.log ((q:ℝ)^2+1)
        ∀ π : ∀ x : clockGroup s×Flat V,JumpWord e hδ hE s τ x→JumpWord e hδ hE s τ x→ℝ,
          (∀ x w w',0≤π x w w')→
          (∀ x w,(∑ w',π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s τ x) x.2 w)→
          (∀ x w',(∑ w,π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s τ x) x.2 w')→
          Measurable (conditionalJumpProbability P.val C e hδ hE s τ t d M π)→
          (∫ x,conditionalJumpProbability P.val C e hδ hE s τ t d M π x ∂Q)≤
            η+(steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t+b₀) q-
              steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t-b₀) q)/a := by
  obtain ⟨N,hN,hAll⟩ := ((eventually_gt_atTop (1:ℕ)).and
    (haar_uniform_displacement_exclusion C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps
      maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK P hRate hD₀ hGap d η hd hη M T₀ hT₀ hAnn)).exists
  let δ₀ := (N:ℝ)^(-(2:ℤ))
  have hδ₀ : 0<δ₀ := zpow_pos (by exact_mod_cast (zero_lt_one.trans hN)) _
  obtain ⟨κ,hκ,hFixed⟩ := original_calendar_jump_inequality P.val C B μ g e σ hδ hE s b hD hMaps hde hs δ₀ hδ₀
  obtain ⟨q,hq,hδq,hMq,hκq⟩ := exists_jump_shift_resolution M (Fintype.card J) δ₀ κ hδ₀ hκ
  let a := (q:ℝ)*κ/2
  have ha : 0<a := by unfold a; positivity
  refine ⟨N,q,hN,hq,a,ha,?_⟩
  intro τ t hτ ht Q b₀ π hπ h₁ h₂ hMeas
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hPhysical := (Measure.quasiMeasurePreserving_fst (μ:=normalized s p H) (ν:=calLaw μ g)).ae
    (normalized_carried_by_stateSpace s p _ hMax H)
  have hCalendar := (Measure.quasiMeasurePreserving_snd (μ:=normalized s p H) (ν:=calLaw μ g)).ae
    (supportedCalendar_ae μ g)
  obtain ⟨U,hU,hUE,hNo⟩ := hAll t ht
  let tail := decodedTailPair e σ hδ hE s τ
  have hTail : Measurable tail := (measurable_decodeCalendarPair s).comp
    ((joint_calendarStep_measurable e σ hδ hE (fun _=>measurable_of_countable _)
      (fun _=>measurable_of_countable _) τ).comp (measurable_physicalCalendarPair s))
  let Bad := tail ⁻¹' U
  have hBad : MeasurableSet Bad := hTail hU
  have hBadMass : Q.real Bad≤η := by
    change (Q (tail ⁻¹' U)).toReal≤η
    rw [←Measure.map_apply hTail hU]
    exact (haar_decoded_calendar_step_joint_law μ g s e σ hδ hD hE hde hs hs₀ p hp hp1 hμ H hW τ hτ) ▸ hUE
  let ξ (i : Fin q) : J→ℝ := fun _=>(i.val:ℝ)/q
  let f (r : ℝ) (i : Fin q) (x : clockGroup s×Flat V) :=
    physicalShiftedInfo P.val C B μ g e hδ hE τ r (ξ i) (physicalCalendarPair s x)
  let F (x : clockGroup s×Flat V) := ∑ i,(f (τ+t+b₀) i x-f (τ+t-b₀) i x)
  let j := conditionalJumpProbability P.val C e hδ hE s τ t d M π
  have hJ (x) : 0≤j x ∧ j x≤1 := conditionalJumpProbability_band P.val C μ g e hδ hE s τ t d M π x
    (hπ x) (h₁ x)
  have hIj : Integrable j Q := (integrable_const 1).mono' hMeas.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hJ x).1]; exact (hJ x).2)
  have hfi (r : ℝ) (i : Fin q) : Integrable (f r i) Q :=
    integrable_original_physical_shifted_info P.val C B P.property μ g e hδ hE Q
      (physicalCalendarPair s) (measurable_physicalCalendarPair s) τ r (ξ i) (fun _=>diagonal_shift_abs_le_one q i)
  have hIF : Integrable F Q := integrable_finset_sum _ (fun i _=>(hfi _ i).sub (hfi _ i))
  have hMean : (∫ x,F x ∂Q)=steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t+b₀) q-
      steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t-b₀) q := by
    unfold F steadyUniformShiftInfo
    rw [integral_finset_sum (f:=fun i x=>f (τ+t+b₀) i x-f (τ+t-b₀) i x)
      _ (fun i _=>(hfi _ i).sub (hfi _ i)),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_sub (hfi _ i) (hfi _ i)]
    unfold f
    rw [steady_shifted_info_exact_prod_integral P.val C B P.property μ g e hδ hE s hD p hp hp1 H hW τ _
      (ξ i) (fun _=>diagonal_shift_abs_le_one q i)]
    rw [steady_shifted_info_exact_prod_integral P.val C B P.property μ g e hδ hE s hD p hp hp1 H hW τ _
      (ξ i) (fun _=>diagonal_shift_abs_le_one q i)]
    congr 2 <;> ring
  have hFixed' (x : clockGroup s×Flat V) (hx : x.1∈clockStateSpace s
      (fun i=>clockDuration (s i) (maxLetter i))) (hC : supportedCalendar μ g x.2)
      (L : Finset (JumpWord e hδ hE s τ x×JumpWord e hδ hE s τ x))
      (hL : ∀ z∈L,z∈jumpPairs P.val C e hδ hE s τ t d M x)
      (hLNo : ∀ z∈L, ¬∃ R : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure R ∧
      R.map Prod.fst=originalJumpTailLaw P.val C μ g e σ hδ hE (embedState x.1.val) x.2 τ t ∧
      R.map Prod.snd=originalJumpTailLaw P.val C μ g e σ hδ hE (embedState x.1.val) x.2 τ t ∧
      R.real (badDisplacement (translatedPrefixCenter P.val C (embedState x.1.val) τ t z.1-
        translatedPrefixCenter P.val C (embedState x.1.val) τ t z.2) δ₀)≤δ₀) :
      (∑ z∈L,π x z.1 z.2)*a≤F x := by
    let v := embedState x.1.val
    have hv := embedded_validSlope x.1.val
    have hD' (i : I) : 0≤(v i).1 := (stateSpace_delays s _ x.1 hx i).1
    have hB' (i : I) : |(v i).2|≤1 := by rw [hv i]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hD' i))
    have hNear (z) (hz : z∈L) (j : J) :
        |translatedPrefixCenter P.val C v τ t z.1 j-translatedPrefixCenter P.val C v τ t z.2 j|/
          ((q:ℝ)^2+1)<1/(q:ℝ) := by
      have hV := (Finset.mem_filter.mp (hL z hz)).2.1 j
      exact (div_le_div_of_nonneg_right hV (by positivity)).trans_lt hMq
    have hBound := hFixed v x.2 τ t q hτ hq P.property hv hD' hs₀ hC (π x) (hπ x) (h₁ x) (h₂ x)
      L hδq hκq hNear hLNo
    unfold F f physicalShiftedInfo
    change _≤∑ i : Fin q,
      ((if physicalDelays v ∧ boundedSlope v then shiftedCalInfo P.val C B μ g e hδ hE τ (τ+t+b₀) (ξ i) v x.2 else 0)-
      (if physicalDelays v ∧ boundedSlope v then shiftedCalInfo P.val C B μ g e hδ hE τ (τ+t-b₀) (ξ i) v x.2 else 0))
    simp only [if_pos (show physicalDelays v ∧ boundedSlope v from ⟨hD',hB'⟩)]
    exact hBound
  have hPos : ∀ᵐ x ∂Q,0≤F x := by
    filter_upwards [hPhysical,hCalendar] with x hx hC
    simpa only [Finset.sum_empty,zero_mul] using hFixed' x hx hC ∅ (by simp) (by simp)
  have hGood : ∀ᵐ x ∂Q,x∉Bad→a*j x≤F x := by
    filter_upwards [hPhysical,hCalendar] with x hx hC hNB
    let L := jumpPairs P.val C e hδ hE s τ t d M x
    have hLNo : ∀ z∈L,¬∃ R : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure R ∧
      R.map Prod.fst=originalJumpTailLaw P.val C μ g e σ hδ hE (embedState x.1.val) x.2 τ t ∧
      R.map Prod.snd=originalJumpTailLaw P.val C μ g e σ hδ hE (embedState x.1.val) x.2 τ t ∧
      R.real (badDisplacement (translatedPrefixCenter P.val C (embedState x.1.val) τ t z.1-
        translatedPrefixCenter P.val C (embedState x.1.val) τ t z.2) δ₀)≤δ₀ := by
      intro z hz
      rw [actualTailLaw_from_decodedPair P.val C μ g e σ hδ hE s hD hde hs hs₀ τ t x hC]
      have hz' := (Finset.mem_filter.mp hz).2
      exact hNo (tail x) hNB _ hz'
    have h := hFixed' x hx hC L (by intro z hz; exact hz) hLNo
    change j x*a≤F x at h
    rwa [mul_comm] at h
  exact conditional_jump_average_bound Q j F hIj hIF (Eventually.of_forall hJ) hPos Bad hBad a η _
    ha hBadMass hGood hMean.le

end MultiplicativeConvolutions.HaarOriginalJumpBound
