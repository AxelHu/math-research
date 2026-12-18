import MultiplicativeConvolutions.HaarDisplacementDeficit
import MultiplicativeConvolutions.DisplacementLargeScale
import MultiplicativeConvolutions.OriginalDisplacementExclusion
import MultiplicativeConvolutions.TransverseProjectionFamily

/-! The original §3 displacement exclusion uniformly over an annulus
of directions with strict projection entropy gap. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarUniformDisplacementExclusion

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

set_option maxHeartbeats 2000000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem haar_uniform_displacement_exclusion
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hGap : ∀ R∈K,D P-1<D R)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) (M T₀ : ℕ) (hT₀ : (3:ℝ)≤(T₀:ℝ)*d)
    (hAnn : ∀ z∈boxAnnulus (J:=J) d M,∃ R∈K,R.val=projectedObservation P.val (transverse z)) :
    ∀ᶠ N : ℕ in atTop,∀ t≥Real.log N,
      let Q := (normalized s p H).prod (calLaw μ g)
      ∃ U : Set (clockGroup s×Flat V),MeasurableSet U ∧ Q.real U≤η ∧
        ∀ q∉U,∀ z∈boxAnnulus (J:=J) d M,
          let Q₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
          let Y (x : Letters m) (j : J) := Real.exp t*obs P.val C (embedState q.1.val) x j
          ¬ ∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧
            π.map Prod.fst=Q₀.map Y ∧ π.map Prod.snd=Q₀.map Y ∧
            π.real (badDisplacement z ((N:ℝ)^(-(2:ℤ))))≤(N:ℝ)^(-(2:ℤ)) := by
  have hρExist : ∃ ρ : ℝ,0<ρ ∧ ρ≤1 ∧ ∀ R∈K,D P-1+ρ<D R := by
    by_cases hNon : K.Nonempty
    · obtain ⟨R,hR,hMin⟩ := (hDlc.lowerSemicontinuousOn K).exists_isMinOn hNon hK
      let ρ := min 1 ((D R-(D P-1))/2)
      have hG := hGap R hR
      have hρP : 0<ρ := lt_min (by norm_num) (by linarith only [hG])
      refine ⟨ρ,hρP,min_le_left _ _,fun R' hR'=>?_⟩
      apply lt_of_lt_of_le _ (hMin hR')
      have hMid : ρ≤(D R-(D P-1))/2 := min_le_right _ _
      linarith only [hMid,hG]
    · exact ⟨1,by norm_num,le_rfl,fun R hR=>False.elim (hNon ⟨R,hR⟩)⟩
  obtain ⟨ρ,hρ,hρ₁,hρGap⟩ := hρExist
  let γ := η*ρ/8
  have hγ : 0<γ := by unfold γ; positivity
  have hSmall : (4/ρ)*γ<η := by
    unfold γ
    have hh : (4/ρ)*(η*ρ/8)=η/2 := by field_simp [hρ.ne']; ring
    rw [hh]
    linarith only [hη]
  let H₀ := 2*Fintype.card J
  obtain ⟨A,c,A',c',hA,hc,hA',hc',hMain⟩ := haar_displacement_deficit_with_bounds C B μ g s hs₀ e σ
    hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    D hDlc hLimit K hK P hRate γ ρ hγ hρ hD₀ hρGap H₀
  let a := logGridSize J B 0+2*Real.log (5^(Fintype.card J):ℕ)
  let G₀ := a+Real.log ((2*(H₀+1)+1)^(Fintype.card J):ℕ)
  let L₀ := Real.log (2*(T₀:ℝ)+1)+Real.log
    ((2*(M+2)+1)^(Fintype.card J)*(2*(H₀+1)+1)^(Fintype.card J):ℕ)
  let G := max G₀ L₀
  filter_upwards [eventually_displacement_scale_all_rates A c A' c' (D P) γ
    (a+Real.log (5^(Fintype.card J):ℕ)) ρ η G hc hc' hρ hSmall] with N hN
  obtain ⟨hN₁,hScale,hInv,hErr⟩ := hN
  intro t ht
  let r := Real.log (N:ℝ)
  let Q := (normalized s p H).prod (calLaw μ g)
  have hr : 0<r := Real.log_pos (by exact_mod_cast hN₁)
  have hG₀ : G₀≤(ρ/4)*r :=
    (le_max_left G₀ L₀).trans (hScale.trans (by nlinarith only [mul_pos hρ hr]))
  have hL₀ : L₀≤(ρ/8)*r := (le_max_right G₀ L₀).trans hScale
  obtain ⟨U,hU,hUM,hDef⟩ := hMain t N hN₁ ht hG₀
  let E : Set (clockGroup s×Flat V) := {q | q.1∉clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i))}
  have hE' : MeasurableSet E := measurable_fst ((isCompact_stateSpace s _).isClosed.measurableSet.compl)
  have hE₀ : Q.real E=0 := by
    have hZ := (Measure.quasiMeasurePreserving_fst (μ:=normalized s p H) (ν:=calLaw μ g)).ae
      (normalized_carried_by_stateSpace s p _ hMax H)
    exact (congrArg ENNReal.toReal (ae_iff.mp hZ)).trans ENNReal.toReal_zero
  refine ⟨U∪E,hU.union hE',?_,?_⟩
  · exact (measureReal_union_le (μ:=Q) _ _).trans (by rw [hE₀,add_zero]; exact hUM.trans hErr)
  · intro q hq z hz
    have hqU : q∉U := fun h=>hq (Or.inl h)
    have hqS : q.1∈clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i)) := by
      by_contra h; exact hq (Or.inr h)
    obtain ⟨j,hj⟩ := hz.2
    have hZmass := squareMass_pos z j (hd.trans_le hj)
    have hRow := transverse_row_bound z hZmass
    obtain ⟨R,hR,hComp⟩ := hAnn z hz
    have hC := hDef q hqU (transverse z) hRow R hR hComp
    rw [hComp] at hC
    let v := embedState q.1.val
    have hDet (i : I) : 0≤(v i).1 := (stateSpace_delays s _ q.1 hqS i).1
    have hZ₀ : (3:ℝ)≤(T₀:ℝ)*|z j| := hT₀.trans (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _))
    let Q₀ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
    have hRetime : (t-r)+Real.log N=t := sub_add_cancel _ _
    let test (u : ℝ) : Prop :=
      conditionalEntropy (joint Q₀
        (fun x=>(clockGridLabel P.val C B (t-r) v x,clockGridLabel (projectedObservation P.val (transverse z)) C B u v x))
        (clockGridLabel P.val C B u v))≤(1-ρ/2)*r
    have hDef' : test ((t-r)+Real.log N) := by rw [hRetime]; exact hC
    have hX := original_displacement_exclusion P.val C B μ g P.property v (embedded_validSlope q.1.val)
      hDet q.2 (t-r) N M H₀ T₀ hN₁ (transverse z) hRow ρ hρ hρ₁ z hz.1 (transverse_annihilates z hZmass)
      j (hd.trans_le hj) hZ₀ hL₀ hInv hDef'
    let conclusion (u : ℝ) : Prop := ¬ ∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧
      π.map Prod.fst=Q₀.map (fun x j=>Real.exp u*obs P.val C v x j) ∧
      π.map Prod.snd=Q₀.map (fun x j=>Real.exp u*obs P.val C v x j) ∧
      π.real (badDisplacement z ((N:ℝ)^(-(2:ℤ))))≤(N:ℝ)^(-(2:ℤ))
    change conclusion ((t-r)+Real.log N) at hX
    rw [hRetime] at hX
    exact hX

end MultiplicativeConvolutions.HaarUniformDisplacementExclusion
