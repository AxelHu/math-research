import MultiplicativeConvolutions.HaarProjectedDisplacementLower
import MultiplicativeConvolutions.HaarDisplacementUpperTailAllRates
import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit

/-! A common good set for the original-coordinate displacement entropy
deficit, with an explicit quantitative bound uniform in time. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarDisplacementDeficit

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

set_option maxHeartbeats 2000000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem haar_displacement_deficit_with_bounds
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (γ ρ : ℝ) (hγ : 0<γ) (hρ : 0<ρ) (hD₀ : 0≤D P)
    (hGap : ∀ R∈K,D P-1+ρ<D R)
    (H₀ : ℕ) :
    ∃ A c A' c' : ℝ,0<A ∧ 0<c ∧ 0<A' ∧ 0<c' ∧
      ∀ (t : ℝ) (N : ℕ),1<N→Real.log N≤t→
      let r := Real.log N
      let a := logGridSize J B 0+2*Real.log (5^(Fintype.card J):ℕ)
      let Q := (normalized s p H).prod (calLaw μ g)
      let ε := A*Real.exp (-c*r)
      let ε' := A'*Real.exp (-c'*r)
      a+Real.log ((2*(H₀+1)+1)^(Fintype.card J):ℕ)≤(ρ/4)*r→
      ∃ U : Set (clockGroup s×Flat V),MeasurableSet U ∧
        Q.real U≤ε+ε'+(4/ρ)*(γ+(a+Real.log (5^(Fintype.card J):ℕ))/r+(D P)*ε) ∧
        ∀ q∉U,∀ T : J→J→ℝ,(∀ j,∑ k,|T j k|≤(H₀:ℝ))→
          ∀ R : Budget (J:=J) C B, R∈K→R.val=projectedObservation P.val T→
          let Q₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
          let v := embedState q.1.val
          conditionalEntropy (joint Q₀
            (fun x=>(clockGridLabel P.val C B (t-r) v x,clockGridLabel R.val C B t v x))
            (clockGridLabel P.val C B t v))≤(1-ρ/2)*r := by
  let l := D P-γ
  let a := logGridSize J B 0+2*Real.log (5^(Fintype.card J):ℕ)
  have ha : 0≤a := by
    unfold a
    exact add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  obtain ⟨A,c,hA,hc,hLower⟩ := haar_projected_displacement_lower_all_rates C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit {P} (isCompact_singleton)
    l (by intro R hR; rw [mem_singleton_iff.mp hR]; exact sub_lt_self _ hγ) P
  obtain ⟨A',c',hA',hc',hProjected⟩ := haar_projected_displacement_lower_all_rates C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK (D P-1+ρ) hGap P
  refine ⟨A,c,A',c',hA,hc,hA',hc',?_⟩
  intro t N hN ht r a' Q ε ε' hLoss
  have hr : 0<r := Real.log_pos (by exact_mod_cast hN)
  have ht' : 0≤t-r := sub_nonneg.mpr ht
  have hε : 0≤ε := mul_nonneg hA.le (Real.exp_pos _).le
  obtain ⟨E,hMeasE,hEM,hEL⟩ := hLower (t-r) r ht' hr.le
  obtain ⟨V₀,hV₀,hVM,hVL⟩ := hProjected (t-r) r ht' hr.le
  let F := fun q=>originalNestedIncrement P.val C B μ g (t-r) N (physicalCalendarPair s q)
  let Y := {q | (D P+ρ/4)*r≤F q}
  let M₀ : Set (clockGroup s×Flat V) := {q | q.1∉clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i))}
  have hY : MeasurableSet Y := measurableSet_le measurable_const
    ((measurable_originalNestedIncrement P.val C B μ g (t-r) N).comp (measurable_physicalCalendarPair s))
  have hM₀ : MeasurableSet M₀ := measurable_fst ((isCompact_stateSpace s _).isClosed.measurableSet.compl)
  have hZero : Q.real M₀=0 := by
    have hz := (Measure.quasiMeasurePreserving_fst (μ:=normalized s p H) (ν:=calLaw μ g)).ae
      (normalized_carried_by_stateSpace s p _ hMax H)
    exact (congrArg ENNReal.toReal (ae_iff.mp hz)).trans ENNReal.toReal_zero
  have hFloor : ∀ q∈Eᶜ,(D P-γ)*Real.log N-a≤F q := by
    intro q hq
    have hLow := hEL q hq P (mem_singleton _)
    change l*r-logGridSize J B 0-2*Real.log (5^(Fintype.card J):ℕ)≤F q at hLow
    unfold a
    linarith only [hLow]
  have hYM : Q.real Y≤ε+(4/ρ)*(γ+(a+Real.log (5^(Fintype.card J):ℕ))/r+(D P)*ε) :=
    haar_displacement_upper_tail_all_rates P.val C B P.property μ g e σ hδ hE s hde hs hD hs₀
      p hp hp1 hμ H hW b hMaps (D P) hRate (t-r) ht' N hN γ ρ a ε
      hD₀ hγ.le hρ ha hε Eᶜ hMeasE.compl
      (by rwa [compl_compl]) hFloor
  let U := Y∪(V₀∪M₀)
  refine ⟨U,hY.union (hV₀.union hM₀),?_,?_⟩
  · have hU := measureReal_union_le (μ:=Q) Y (V₀∪M₀)
    have hV := measureReal_union_le (μ:=Q) V₀ M₀
    change Q.real U≤_
    linarith only [hU,hV,hYM,hVM,hZero]
  · intro q hq T hT R hR hRT
    have hqY : q∉Y := fun h=>hq (Or.inl h)
    have hqV : q∉V₀ := fun h=>hq (Or.inr (Or.inl h))
    have hqS : q.1∈clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i)) := by
      by_contra h; exact hq (Or.inr (Or.inr h))
    have hUp : F q≤(D P+ρ/4)*r := le_of_not_ge hqY
    have hDN := hVL q hqV R hR
    have hrEq : t-r+r=t := sub_add_cancel _ _
    let Q₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
    let v := embedState q.1.val
    have hUpper : conditionalEntropy (joint Q₀ (clockGridLabel P.val C B (t-r) v)
        (clockGridLabel P.val C B (t-r+r) v))≤(D P+ρ/4)*r := hUp
    have hLower' : (D P-1+ρ)*r-a≤conditionalEntropy (joint Q₀ (clockGridLabel P.val C B (t-r) v)
        (clockGridLabel (projectedObservation P.val T) C B (t-r+r) v)) := by
      rw [←hRT]
      linarith only [hDN]
    have hDef := original_pointwise_displacement_deficit P.val C B μ g P.property v
      (embedded_validSlope q.1.val) (fun i=>(stateSpace_delays s _ q.1 hqS i).1) q.2 (t-r) r
      T H₀ hT ((D P+ρ/4)*r) ((D P-1+ρ)*r-a) hUpper hLower'
    let hDep (x : ℝ) : Prop :=
      conditionalEntropy (joint Q₀
        (fun y=>(clockGridLabel P.val C B (t-r) v y,clockGridLabel R.val C B x v y))
        (clockGridLabel P.val C B x v))≤(1-ρ/2)*r
    have hDone : hDep (t-r+r) := by
      unfold hDep
      rw [hRT]
      change _≤_ at hDef
      exact hDef.trans (by nlinarith only [hLoss])
    rw [hrEq] at hDone
    exact hDone

end MultiplicativeConvolutions.HaarDisplacementDeficit
