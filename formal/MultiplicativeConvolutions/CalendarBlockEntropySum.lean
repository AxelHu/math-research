import MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! On every supported calendar, the entropy of the full readout
dominates the sum of actual stopped center-label entropies, with
one uniform loss per block. The leftover depth need not be integral. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarBlockEntropySum

open Set Filter MeasureTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def calendarStep (r : ℝ) (q : State I×Flat V) : State I×Flat V :=
  (nextCalState e σ hδ hE r q.1 q.2,rest (calCut e hδ hE r (fun i=>(q.1 i).1) q.2) q.2)

def calendarRun (r : ℝ) : ℕ→State I×Flat V→State I×Flat V
  | 0,q=>q
  | n+1,q=>calendarRun r n (calendarStep e σ hδ hE r q)

variable [∀ i,NeZero (m i)]
    (s b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    (hs₀ : ∀ i j,0 < |s i j|) (hD : ∀ i j,δ≤clockDuration (s i) j)

omit [∀ i,NeZero (m i)] in
include hde hs hs₀ hD in
theorem supported_calendarStep_valid (r : ℝ) (q : State I×Flat V)
    (hq : validSlope q.1) (hSup : supportedCalendar μ g q.2) :
    validSlope (calendarStep e σ hδ hE r q).1 ∧
      (∀ i,0≤((calendarStep e σ hδ hE r q).1 i).1) ∧
      supportedCalendar μ g (calendarStep e σ hδ hE r q).2 := by
  obtain ⟨x,hx⟩ := (posterior_support_pointwise μ g q.2 hSup).exists
  have hEq : (calendarStep e σ hδ hE r q).1=advance s hδ hD r q.1 (fun i j=>x (i,j)) :=
    (nextCalState_exact g s e σ hde hs hδ hD hE r q.1 q.2 x hx).symm
  refine ⟨?_,?_,supportedCalendar_tail μ g q.2 _ hSup⟩
  · rw [hEq]
    exact actual_advance_validSlope s hs₀ hδ hD r q.1 hq _
  · intro i
    rw [hEq]
    exact actual_advance_nonnegativeDelay s hδ hD r q.1 _ i

set_option maxHeartbeats 1700000 in
include hB hMaps hde hs hs₀ hD in
theorem supported_calendar_entropy_sum (r : ℝ) (hr : 0≤r) (N : ℕ) :
    ∀ (q : State I×Flat V) (t : ℝ),0≤t→(N:ℝ)*r≤t→
      validSlope q.1→(∀ i,0≤(q.1 i).1)→supportedCalendar μ g q.2→
      (∑ i∈Finset.range N,
        (centerCalEntropy P C B μ g e hδ hE r (calendarRun e σ hδ hE r i q).1
          (calendarRun e σ hδ hE r i q).2-(blockCost J B+centerCost J B)))
        ≤calEntropy P C B μ g t q.1 q.2 := by
  induction N with
  | zero =>
    intro q t _ _ _ _ _
    simp only [Finset.range_zero,Finset.sum_empty]
    exact (calendar_entropy_band P C B μ g t q.1 q.2).1
  | succ N ih =>
    intro q t ht hdepth hq hDelay hSup
    let step := calendarStep e σ hδ hE r q
    have hS := supported_calendarStep_valid μ g e σ hδ hE s hde hs hs₀ hD r q hq hSup
    have hj : 0≤t-r := by
      rw [Nat.cast_succ,add_mul,one_mul] at hdepth
      linarith only [hdepth,mul_nonneg (Nat.cast_nonneg N) hr]
    have hd : (N:ℝ)*r≤t-r := by
      rw [Nat.cast_succ,add_mul,one_mul] at hdepth
      linarith only [hdepth]
    have hRest := ih step (t-r) hj hd hS.1 hS.2.1 hS.2.2
    have hStep := original_supported_calendar_block_entropy P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE
      r (t-r) hr hj q.1 hq hDelay q.2 hSup
    dsimp only at hStep
    rw [show r+(t-r)=t by ring] at hStep
    have hCenter := supported_calendar_center_entropy_close P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE
      r q.1 hq hDelay q.2 hSup
    have hEq : (∑ i∈Finset.range (N+1),
        (centerCalEntropy P C B μ g e hδ hE r (calendarRun e σ hδ hE r i q).1
          (calendarRun e σ hδ hE r i q).2-(blockCost J B+centerCost J B))) =
        (∑ i∈Finset.range N,
          (centerCalEntropy P C B μ g e hδ hE r (calendarRun e σ hδ hE r i step).1
            (calendarRun e σ hδ hE r i step).2-(blockCost J B+centerCost J B)))+
        (centerCalEntropy P C B μ g e hδ hE r q.1 q.2-(blockCost J B+centerCost J B)) := by
      rw [Finset.sum_range_succ']
      rfl
    rw [hEq]
    change calEntropy P C B μ g r q.1 q.2+
      calEntropy P C B μ g (t-r) step.1 step.2-blockCost J B≤calEntropy P C B μ g t q.1 q.2 at hStep
    linarith only [hRest,hStep,(abs_le.mp hCenter).1]

end MultiplicativeConvolutions.CalendarBlockEntropySum
