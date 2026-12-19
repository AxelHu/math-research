import MultiplicativeConvolutions.CalendarBlockEntropySum
import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.CalendarCenterNearbyReadout

/-! The stopped-block entropy sum is jointly measurable and has
uniform grid-scale stability under changes in the readout matrix. -/
noncomputable section
namespace MultiplicativeConvolutions.JointCalendarRunMeasurable

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
open MultiplicativeConvolutions.CalendarCenterNearbyReadout
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarBlockEntropySum
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

omit [Fintype I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem joint_calendarStep_measurable (he : ∀ i,Measurable (e i)) (hσ : ∀ i,Measurable (σ i)) (r : ℝ) :
    Measurable (calendarStep e σ hδ hE r) := by
  let hcut (q : State I×Flat V) := calCut e hδ hE r (fun i=>(q.1 i).1) q.2
  have hk (i : I) : Measurable (fun q=>hcut q i) :=
    (measurable_pi_apply i).comp (measurable_state_calCut e hδ hE he r)
  unfold calendarStep
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    have hci : Measurable (fun q : State I×Flat V=>fun j=>q.2 (i,j)) :=
      measurable_pi_lambda _ fun j=>(measurable_pi_apply (i,j)).comp measurable_snd
    have h1 := measurable_of_measurable_index (hk i)
      (fun k q=>elapsed (e i) (fun j=>q.2 (i,j)) k)
      (fun k=>(measurable_calendar_elapsed (he i) k).comp hci)
    have h2 := measurable_of_measurable_index (hk i)
      (fun k (q : State I×Flat V)=>∏ j∈Finset.range k,σ i (q.2 (i,j)))
      (fun k=>Finset.measurable_prod _ fun j _=>(hσ i).comp ((measurable_pi_apply (i,j)).comp measurable_snd))
    have hF : Measurable (fun q : State I×Flat V=>(q.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    have hS : Measurable (fun q : State I×Flat V=>(q.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
    exact ((hF.add h1).sub_const r).prodMk ((measurable_const.mul hS).mul h2)
  · exact measurable_pi_lambda _ (fun p : I×ℕ=>
      measurable_of_measurable_index (Y:=V p.1) (hk p.1)
        (fun n (q : State I×Flat V)=>q.2 (p.1,n+p.2))
        (fun n=>(measurable_pi_apply (p.1,n+p.2)).comp measurable_snd))

omit [Fintype I] in
theorem joint_calendarRun_measurable (r : ℝ) (N : ℕ) :
    Measurable (calendarRun e σ hδ hE r N) := by
  induction N with
  | zero => exact measurable_id
  | succ N ih => exact ih.comp (joint_calendarStep_measurable e σ hδ hE
      (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) r)

variable {J : Type*} [Fintype J] {m : I→ℕ} {E : I→Set ℝ} [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

def centerEntropySum (r : ℝ) (N : ℕ) (q : State I×Flat V) : ℝ :=
  ∑ i∈Finset.range N, centerCalEntropy P C B μ g e hδ hE r
    (calendarRun e σ hδ hE r i q).1 (calendarRun e σ hδ hE r i q).2

theorem centerEntropySum_measurable (r : ℝ) (N : ℕ) :
    Measurable (centerEntropySum e σ hδ hE P C B μ g r N) := by
  unfold centerEntropySum
  apply Finset.measurable_sum
  intro i _
  exact (measurable_centerCalEntropy P C B μ g e hδ hE r).comp
    (joint_calendarRun_measurable e σ hδ hE r i)

variable (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)

omit [∀ i,NeZero (m i)] in
include hD hde hs hs₀ in
theorem supported_calendarRun_valid (r : ℝ) (N : ℕ) :
    ∀ (q : State I×Flat V),validSlope q.1→(∀ i,0≤(q.1 i).1)→supportedCalendar μ g q.2→
      let z := calendarRun e σ hδ hE r N q
      validSlope z.1 ∧ (∀ i,0≤(z.1 i).1) ∧ supportedCalendar μ g z.2 := by
  induction N with
  | zero =>
    intro q hS hDelay hSup
    exact ⟨hS,hDelay,hSup⟩
  | succ N ih =>
    intro q hS _ hSup
    have H := supported_calendarStep_valid μ g e σ hδ hE s hde hs hs₀ hD r q hS hSup
    exact ih _ H.1 H.2.1 H.2.2

set_option maxHeartbeats 1200000 in
include hD hde hs hs₀ in
theorem centerEntropySum_close_of_readout (P' : J→I→ℝ)
    (hP : ∀ j,diameterBudget P C j≤B) (hP' : ∀ j,diameterBudget P' C j≤B)
    (r : ℝ) (N : ℕ) (q : State I×Flat V) (hS : validSlope q.1)
    (hDelay : ∀ i,0≤(q.1 i).1) (hSup : supportedCalendar μ g q.2)
    (hNear : ∀ j,Real.exp r*diameterBudget (fun a i=>P a i-P' a i) C j≤1) :
    |centerEntropySum e σ hδ hE P C B μ g r N q-centerEntropySum e σ hδ hE P' C B μ g r N q|
      ≤(N:ℝ)*centerCost J 1 := by
  unfold centerEntropySum
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H (i : ℕ) : |centerCalEntropy P C B μ g e hδ hE r (calendarRun e σ hδ hE r i q).1
      (calendarRun e σ hδ hE r i q).2-centerCalEntropy P' C B μ g e hδ hE r
        (calendarRun e σ hδ hE r i q).1 (calendarRun e σ hδ hE r i q).2|≤centerCost J 1 := by
    let z := calendarRun e σ hδ hE r i q
    have hZ := supported_calendarRun_valid e σ hδ hE μ g s hD hde hs hs₀ r i q hS hDelay hSup
    have hB (a : I) : |(z.1 a).2|≤1 := by
      rw [hZ.1 a,←Real.exp_zero,Real.exp_le_exp]
      exact neg_nonpos.mpr (hZ.2.1 a)
    exact centerCalEntropy_close_readout C B μ g e hδ hE P P' hP hP' r z.1 z.2 hB hNear
  exact (Finset.sum_le_sum (fun i _=>H i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

end MultiplicativeConvolutions.JointCalendarRunMeasurable
