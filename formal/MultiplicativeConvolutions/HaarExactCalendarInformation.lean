import MultiplicativeConvolutions.CalendarExactInformationMeasurable
import MultiplicativeConvolutions.CalendarInformationBounds
import MultiplicativeConvolutions.OriginalClockObservableMeans

/-! Additivity of the exact stopped information averaged over the
full original calendar and the original stationary Haar state. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarExactCalendarInformation

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockObservableMeans
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def physicalDelays (c₀ : State I) : Prop := ∀ i,0≤(c₀ i).1

theorem measurableSet_physicalDelays : MeasurableSet {c₀ : State I | physicalDelays c₀} := by
  have e : {c₀ : State I | physicalDelays c₀} = ⋂ i,{c₀ : State I | 0 ≤ (c₀ i).1} := by
    ext c₀
    simp only [mem_setOf_eq,mem_iInter,physicalDelays]
  rw [e]
  exact MeasurableSet.iInter (fun i=>measurableSet_le measurable_const
    ((measurable_fst : Measurable (Prod.fst : ℝ×ℝ→ℝ)).comp (measurable_pi_apply i)))

def physicalExactInfo (t : ℝ) (q : State I×Flat V) : ℝ :=
  if physicalDelays q.1 then safeCalExactInfo P C μ g e hδ hE t q.1 q.2 else 0

omit [Fintype J] in
theorem physicalExactInfo_eq (t : ℝ) (q : State I×Flat V)
    (hDelay : physicalDelays q.1) (hSlope : boundedSlope q.1) :
    physicalExactInfo P C μ g e hδ hE t q=calExactInfo P C μ g e hδ hE t q.1 q.2 := by
  simp only [physicalExactInfo,if_pos hDelay,safeCalExactInfo,if_pos hSlope]

theorem measurable_physicalExactInfo (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) :
    Measurable (physicalExactInfo P C μ g e hδ hE t) :=
  Measurable.ite (measurable_fst measurableSet_physicalDelays)
    (measurable_safeCalExactInfo P C B μ g e hδ hE hB t) measurable_const

omit [Fintype J] in
theorem physicalExactInfo_band (t : ℝ) (q : State I×Flat V) :
    0≤physicalExactInfo P C μ g e hδ hE t q ∧
      physicalExactInfo P C μ g e hδ hE t q≤wordBudget m δ t := by
  have h0 : 0≤wordBudget m δ t := Real.log_natCast_nonneg _
  by_cases hd : physicalDelays q.1
  · by_cases hs : boundedSlope q.1
    · rw [physicalExactInfo_eq P C μ g e hδ hE t q hd hs]
      exact calExactInfo_band P C μ g e hδ hE t q.1 q.2 hd
    · simp only [physicalExactInfo,if_pos hd,safeCalExactInfo,if_neg hs]
      exact ⟨le_rfl,h0⟩
  · simp only [physicalExactInfo,if_neg hd]
    exact ⟨le_rfl,h0⟩

variable (s : ∀ i,Fin (m i)→ℝ) (p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s))

def informationAt (t : ℝ) (v : clockGroup s) : ℝ :=
  meanObs μ g (physicalExactInfo P C μ g e hδ hE t) (embedState v.val)

def steadyExactInformation (t : ℝ) : ℝ :=
  ∫ v,informationAt P C μ g e hδ hE s t v ∂normalized s p H

theorem steadyExactInformation_nonneg (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) :
    0≤steadyExactInformation P C μ g e hδ hE s p H t := by
  apply integral_nonneg_of_ae
  refine Eventually.of_forall fun v=>?_
  exact (meanObs_band μ g _ (measurable_physicalExactInfo P C μ g e hδ hE B hB t) _
    (fun q=>(physicalExactInfo_band P C μ g e hδ hE t q).1)
    (fun q=>(physicalExactInfo_band P C μ g e hδ hE t q).2) (embedState v.val)).1

variable [∀ i,NeZero (m i)] [H.IsAddHaarMeasure]
  (eσ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
  (hs : ∀ i j,s i j=eσ i (g i j)) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hs₀ : ∀ i j,0 < |s i j|)
  (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
  (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
  (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)

set_option maxHeartbeats 2000000 in
include hde hs hD hs₀ hp hp1 hμ hL hB hMaps in
theorem steadyExactInformation_add (t u : ℝ) (ht : 0≤t) (hu : 0≤u) :
    steadyExactInformation P C μ g e hδ hE s p H (t+u)=
      steadyExactInformation P C μ g e hδ hE s p H t+
      steadyExactInformation P C μ g e hδ hE s p H u := by
  let M := normalized s p H
  let W := fun _ : I=>L
  haveI : IsProbabilityMeasure M := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  let f r := physicalExactInfo P C μ g e hδ hE r
  let K r := wordBudget m δ r
  let A (r : ℝ) (v : clockGroup s) := informationAt P C μ g e hδ hE s r v
  have hf r : Measurable (f r) := measurable_physicalExactInfo P C μ g e hδ hE B hB r
  have hb r (q : State I×Flat V) : 0≤f r q ∧ f r q≤K r := physicalExactInfo_band P C μ g e hδ hE r q
  have hA r : Measurable (A r) := (measurable_meanObs μ g _ (hf r)).comp
    (measurable_physical_embed.comp measurable_subtype_coe)
  have hAB r (v : clockGroup s) : 0≤A r v ∧ A r v≤K r :=
    meanObs_band μ g _ (hf r) _ (fun q=>(hb r q).1) (fun q=>(hb r q).2) (embedState v.val)
  have hAI r : Integrable (A r) M :=
    Integrable.of_bound (hA r).aestronglyMeasurable _ (Eventually.of_forall fun v=>by
      rw [Real.norm_of_nonneg (hAB r v).1]; exact (hAB r v).2)
  let T := expectReal s hδ hD μ t (A u)
  have hTM : Measurable T :=
    (measurable_expectReal s hδ hD μ hs₀ (A u) (hA u) (fun v=>(hAB u v).1)).comp
      ((measurable_const : Measurable (fun _ : clockGroup s=>t)).prodMk measurable_id)
  have hTI : Integrable T M :=
    Integrable.of_bound hTM.aestronglyMeasurable (K u) (Eventually.of_forall fun v=>by
      have h := expectReal_in_band s hδ hD μ hs₀ t (A u) v (hA u) (fun v=>(hAB u v).1)
        (Real.log_natCast_nonneg _) (fun v=>(hAB u v).2)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have hAdd : ∀ᵐ v ∂M,A (t+u) v=A t v+T v := by
    filter_upwards [normalized_carried_by_stateSpace s p W hL H] with v hv
    let c₀ := embedState v.val
    have hc₀ : physicalDelays c₀ := fun i=>(stateSpace_delays s W v hv i).1
    have hc : validSlope c₀ := embedded_validSlope v.val
    have hSlope : boundedSlope c₀ := by
      intro i
      rw [hc i,←Real.exp_zero,Real.exp_le_exp]
      exact neg_nonpos.mpr (hc₀ i)
    let next c := (nextCalState e eσ hδ hE t c₀ c,rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
    have hNext : Measurable next := measurable_nextCalState_and_tail e eσ hδ hE
      (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t c₀
    have hGood := posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    have hUC := actual_calendar_information_add P C B hB μ g b s hMaps e eσ hde hs hs₀ hδ hD hE
      t u hu c₀ hc hc₀
    have hEq : ∀ᵐ c ∂calLaw μ g, f (t+u) (c₀,c)=f t (c₀,c)+f u (next c) := by
      filter_upwards [hUC,hGood] with c hE' hG
      obtain ⟨x,hx⟩ := hG.exists
      have he := nextCalState_exact g s e eσ hde hs hδ hD hE t c₀ c x hx
      have hd' : physicalDelays (next c).1 := by
        change physicalDelays (nextCalState e eσ hδ hE t c₀ c)
        rw [←he]
        intro i
        exact actual_advance_nonnegativeDelay s hδ hD t c₀ _ i
      have hs' : boundedSlope (next c).1 := by
        change boundedSlope (nextCalState e eσ hδ hE t c₀ c)
        rw [←he]
        exact actual_advance_slope_le_one s hs₀ hδ hD t c₀ hc _
      unfold f
      rw [physicalExactInfo_eq P C μ g e hδ hE (t+u) (c₀,c) hc₀ hSlope,
        physicalExactInfo_eq P C μ g e hδ hE t (c₀,c) hc₀ hSlope,
        physicalExactInfo_eq P C μ g e hδ hE u (next c) hd' hs']
      exact hE'
    have hI₁ : Integrable (fun c=>f t (c₀,c)) (calLaw μ g) :=
      Integrable.of_bound ((hf t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
        (Eventually.of_forall fun c=>by rw [Real.norm_of_nonneg (hb t _).1]; exact (hb t _).2)
    have hI₂ : Integrable (fun c=>f u (next c)) (calLaw μ g) :=
      Integrable.of_bound ((hf u).comp hNext).aestronglyMeasurable _
        (Eventually.of_forall fun c=>by rw [Real.norm_of_nonneg (hb u _).1]; exact (hb u _).2)
    have hT : (∫ c,f u (next c) ∂calLaw μ g)=T v := by
      rw [original_fresh_observable_mean μ g s e eσ hde hs hδ hD hE t c₀ (f u) (hf u) (K u)
        (fun q=>(hb u q).1) (fun q=>(hb u q).2)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change meanObs μ g (f u) (advance s hδ hD t c₀ x)=
        meanObs μ g (f u) (embedState (groupAdvance s hδ hD t v x).val)
      rw [embed_groupAdvance s hs₀ hδ hD]
    change (∫ c,f (t+u) (c₀,c) ∂calLaw μ g)=(∫ c,f t (c₀,c) ∂calLaw μ g)+T v
    have hIeq : (∫ c,f t (c₀,c)+f u (next c) ∂calLaw μ g)=
        (∫ c,f t (c₀,c) ∂calLaw μ g)+(∫ c,f u (next c) ∂calLaw μ g) := integral_add hI₁ hI₂
    rw [integral_congr_ae hEq,hIeq,hT]
  have hStat : (∫ v,T v ∂M)=∫ v,A u v ∂M :=
    expectReal_stationary s hδ hD μ hs₀ p (fun i j=>(hp i j).le) hp1 hμ t ht H (A u) (hA u)
      (fun v=>(hAB u v).1) (K u) (fun v=>(hAB u v).2)
  change (∫ v,A (t+u) v ∂M)=(∫ v,A t v ∂M)+(∫ v,A u v ∂M)
  have hIeq : (∫ v,A t v+T v ∂M)=(∫ v,A t v ∂M)+(∫ v,T v ∂M) := integral_add (hAI t) hTI
  rw [integral_congr_ae hAdd,hIeq,hStat]

end MultiplicativeConvolutions.HaarExactCalendarInformation
