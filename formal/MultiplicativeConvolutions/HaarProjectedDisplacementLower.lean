import MultiplicativeConvolutions.JointCompactOriginalCalendarTail
import MultiplicativeConvolutions.HaarTransportJointException
import MultiplicativeConvolutions.OriginalProjectedConditionalGrid

/-! Simultaneous lower bounds for the original fine projected grid
given a coarse unprojected grid, outside one Haar/calendar exception. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarProjectedDisplacementLower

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

set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem haar_projected_displacement_lower
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u) (hD₀ : ∀ R∈K,u<D R)
    (P : Budget (J:=J) C B) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (t r : ℝ),0≤t→0≤r→
      let Q := (normalized s p H).prod (calLaw μ g)
      ∃ U : Set (clockGroup s×Flat V),MeasurableSet U ∧ Q.real U≤A*Real.exp (-c*r) ∧
        ∀ q∉U,∀ R∈K,
          let μ₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
          let v := embedState q.1.val
          u*r-logGridSize J B 0-2*Real.log (5^(Fintype.card J):ℕ)≤
            conditionalEntropy (joint μ₀ (clockGridLabel P.val C B t v)
              (clockGridLabel R.val C B (t+r) v)) := by
  obtain ⟨A,c,hA,hc,hBound⟩ :=
    joint_original_calendar_concentration_uniform C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps
      maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK u hu hD₀
  refine ⟨A,c,hA,hc,fun t r ht hr=>?_⟩
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  haveI : IsProbabilityMeasure G :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  obtain ⟨V₀,hV₀,hGood⟩ := hBound r hr
  let F := calendarStep e σ hδ hE t ∘ physicalCalendarPair (V:=V) s
  have hF : Measurable F := (joint_calendarStep_measurable e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t).comp (measurable_physicalCalendarPair s)
  let E₁ : Set (clockGroup s×Flat V) := {q | q.1∉clockStateSpace s
    (fun i=>clockDuration (s i) (maxLetter i))}
  let E₂ : Set (clockGroup s×Flat V) := {q | ¬ supportedCalendar μ g q.2}
  have hE₁ : MeasurableSet E₁ :=
    measurable_fst ((isCompact_stateSpace s _).isClosed.measurableSet.compl)
  have hE₂ : MeasurableSet E₂ := measurable_snd ((measurableSet_supportedCalendar μ g).compl)
  let U := F ⁻¹' V₀ ∪ (E₁ ∪ E₂)
  have hn₁ : Q.real E₁=0 := by
    have h := (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae
      (normalized_carried_by_stateSpace s p _ hMax H)
    exact (congrArg ENNReal.toReal (ae_iff.mp h)).trans ENNReal.toReal_zero
  have hn₂ : Q.real E₂=0 := by
    have h := (Measure.quasiMeasurePreserving_snd (μ:=G) (ν:=calLaw μ g)).ae
      (supportedCalendar_ae μ g)
    exact (congrArg ENNReal.toReal (ae_iff.mp h)).trans ENNReal.toReal_zero
  refine ⟨U,(hF hV₀).union (hE₁.union hE₂),?_,?_⟩
  · have hTransport := haar_transport_joint_exception μ g s e σ hδ hD hE hde hs hs₀ p hp hp1 hμ H hW
      maxLetter hMax t ht V₀ hV₀ (A*Real.exp (-c*r)) (by positivity)
      (fun v=>(hGood v).1)
    have hNull : Q.real (E₁∪E₂)=0 := measureReal_union_null hn₁ hn₂
    exact (measureReal_union_le _ _).trans (by rw [hNull,add_zero]; exact hTransport)
  · intro q hq R hR
    have h1 : q.1∈clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i)) := by
      by_contra h; exact hq (Or.inr (Or.inl h))
    have h2 : supportedCalendar μ g q.2 := by
      by_contra h; exact hq (Or.inr (Or.inr h))
    have h3 : F q∉V₀ := fun h=>hq (Or.inl h)
    let v := embedState q.1.val
    let l := calCut e hδ hE t (fun i=>(v i).1) q.2
    have hv := embedded_validSlope q.1.val
    have hDelay (i : I) : 0≤(v i).1 := (stateSpace_delays s _ q.1 h1 i).1
    obtain ⟨x,hx⟩ := (posterior_support_pointwise μ g q.2 h2).exists
    let y : Path m := fun i n=>x (i,n)
    let q' : admissible s maxLetter :=
      ⟨groupAdvance s hδ hD t q.1 y,groupAdvance_preserves_stateSpace s hs₀ hδ hD
        (fun i=>clockDuration (s i) (maxLetter i)) hMax q.1 h1 y ht⟩
    have hv' : embedState q'.val.val=nextCalState e σ hδ hE t v q.2 := by
      change embedState (groupAdvance s hδ hD t q.1 y).val=_
      rw [embed_groupAdvance s hs₀ hδ hD]
      exact nextCalState_exact g s e σ hde hs hδ hD hE t v q.2 x hx
    have hTail : (embedState q'.val.val,rest l q.2)∉V₀ := by
      rw [hv']
      exact h3
    have hEnt := (hGood q').2 (rest l q.2) hTail R hR
    rw [hv'] at hEnt
    have hOff := mixed_conditional_grid_tail_lower P.val C B μ g e σ hδ hE s b hD
      hMaps hde hs hs₀ R.val P.property R.property t r ht v hv hDelay q.2 h2
    exact le_trans (sub_le_sub_right (sub_le_sub_right hEnt _) _) hOff

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison

set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem haar_projected_displacement_lower_all_rates
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hD₀ : ∀ R∈K,u<D R)
    (P : Budget (J:=J) C B) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (t r : ℝ),0≤t→0≤r→
      let Q := (normalized s p H).prod (calLaw μ g)
      ∃ U : Set (clockGroup s×Flat V),MeasurableSet U ∧ Q.real U≤A*Real.exp (-c*r) ∧
        ∀ q∉U,∀ R∈K,
          let μ₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
          let v := embedState q.1.val
          u*r-logGridSize J B 0-2*Real.log (5^(Fintype.card J):ℕ)≤
            conditionalEntropy (joint μ₀ (clockGridLabel P.val C B t v)
              (clockGridLabel R.val C B (t+r) v)) := by

  by_cases hu : 0≤u
  · exact haar_projected_displacement_lower C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps
      maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK u hu hD₀ P
  · refine ⟨1,1,by norm_num,by norm_num,fun t r _ hr=>?_⟩
    refine ⟨∅,MeasurableSet.empty,by simp only [measureReal_empty,one_mul]; positivity,?_⟩
    intro q _ R _
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
    let j := joint Q (clockGridLabel P.val C B t (embedState q.1.val))
      (clockGridLabel R.val C B (t+r) (embedState q.1.val))
    have hE (a b) : 0≤j a b := ENNReal.toReal_nonneg
    have hE₀ : 0≤conditionalEntropy j := by
      unfold conditionalEntropy
      exact Finset.sum_nonneg fun a _=>mul_nonneg (marginal_nonneg j hE a)
        (Finset.sum_nonneg fun b _=>entropyTerm_nonneg (cond_nonneg j hE a b) (cond_le_one j hE a b))
    have hL : u*r-logGridSize J B 0-2*Real.log (5^(Fintype.card J):ℕ)≤0 := by
      have h1 : u*r≤0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) hr
      have h2 : 0≤logGridSize J B 0 := Real.log_natCast_nonneg _
      have h3 : 0≤Real.log (5^(Fintype.card J):ℕ) := Real.log_natCast_nonneg _
      linarith only [h1,h2,h3]
    exact hL.trans hE₀

end MultiplicativeConvolutions.HaarProjectedDisplacementLower
