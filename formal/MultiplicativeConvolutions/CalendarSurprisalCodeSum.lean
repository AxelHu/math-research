import MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
import MultiplicativeConvolutions.JointCalendarRunMeasurable
import MultiplicativeConvolutions.CalendarRunOriginalPath
import MultiplicativeConvolutions.OriginalCenterReadingAdapted
import MultiplicativeConvolutions.OriginalCenterSurprisalMean
import MultiplicativeConvolutions.CenterSurprisalPrefix
import MultiplicativeConvolutions.OriginalCalendarCenterDrift
import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! The realized entropy of one clock block is already measurable
after that block stops. Longer unobserved calendars cannot change it. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarSurprisalCodeSum

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.DependentShiftedCuts
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.OriginalStoppedKeyFiltration
open MultiplicativeConvolutions.OriginalCalendarCenterDrift
open MultiplicativeConvolutions.OriginalCenterReadingAdapted
open MultiplicativeConvolutions.OriginalCenterSurprisalMean
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.CenterSurprisalPrefix
open MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
open MultiplicativeConvolutions.CalendarCenterSurprisalBound
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open MultiplicativeConvolutions.CalendarRunOriginalPath
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.CalendarInformationBounds
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j))



variable (σ : ∀ i,V i→ℝ) (hs : ∀ i j,s i j=σ i (g i j))

def calendarWordStep (r : ℝ) (z : (State I×Flat V)×Letters m) :
    (State I×Flat V)×Letters m :=
  (calendarStep e σ hδ hE r z.1,
    rest (calCut e hδ hE r (fun i=>(z.1.1 i).1) z.1.2) z.2)

omit [∀ i,NeZero (m i)] in
theorem measurable_calendarWordStep (r : ℝ) :
    Measurable (calendarWordStep e hδ hE σ r : ((State I×Flat V)×Letters m)→_ ) := by
  have hc : Measurable (fun z : (State I×Flat V)×Letters m=>
      calCut e hδ hE r (fun i=>(z.1.1 i).1) z.1.2) :=
    (measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) r).comp measurable_fst
  have hStep : Measurable (calendarStep e σ hδ hE r) :=
    joint_calendarStep_measurable e σ hδ hE (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) r
  have hk (k : I→ℕ) : Measurable (fun z : (State I×Flat V)×Letters m=>rest k z.2) :=
    (measurable_rest k).comp measurable_snd
  exact (hStep.comp measurable_fst).prodMk (measurable_of_countable_index hc _ hk)

def calendarSurprisalSum (r : ℝ) : ℕ→((State I×Flat V)×Letters m)→ℝ
  | 0,_=>0
  | N+1,z=>centerSurprisal P C B μ g e hδ hE r z.1.1 z.1.2 z.2+
      calendarSurprisalSum r N (calendarWordStep e hδ hE σ r z)

theorem measurable_calendarSurprisalSum (r : ℝ) (N : ℕ) :
    Measurable (calendarSurprisalSum P C B μ g e hδ hE σ r N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    exact (measurable_centerSurprisal P C B μ g e hδ hE r).add
      (ih.comp (measurable_calendarWordStep e hδ hE σ r))

omit [Fintype I] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
include hde hs in
theorem original_calendarWordStep (r : ℝ) (c₀ : State I) (x : Path m) :
    calendarWordStep e hδ hE σ r ((c₀,calendarPath g x),flatLetters x)=
      ((advance s hδ hD r c₀ x,calendarPath g (unused s hδ hD r c₀ x)),
        flatLetters (unused s hδ hD r c₀ x)) := by
  have ht := next_state_tail_calendar_exact g s e σ hde hs hδ hD hE r c₀ x
  apply Prod.ext ht
  funext p
  change x p.1 (calCut e hδ hE r (fun i=>(c₀ i).1) (calendarPath g x) p.1+p.2)=
    x p.1 (stateCut s hδ hD r c₀ x p.1+p.2)
  rw [calCut_actual_calendarPath g e hδ hE s hD hde c₀ x r p.1]

set_option maxHeartbeats 1600000 in
include hde hs in
theorem original_calendarSurprisalSum (q r : ℝ) (hr : 0≤r) (hq : 0<q) (hq₁ : q≤1)
    (hAtom : ∀ i j,ENNReal.ofReal q≤μ i {j}) (N : ℕ) :
    ∀ (c₀ : State I) (x : Path m),(∀ i,0≤(c₀ i).1) →
    calendarSurprisalSum P C B μ g e hδ hE σ r N ((c₀,calendarPath g x),flatLetters x)=
      ∑ i∈Finset.range N,centerBlockSurprisal P C B μ g e hδ hE s hD q ((i:ℝ)*r) r c₀ x := by
  induction N with
  | zero =>
    intro c₀ x _
    simp [calendarSurprisalSum]
  | succ N ih =>
    intro c₀ x hDelay
    rw [calendarSurprisalSum,original_calendarWordStep g e hδ hE s hD hde σ hs r c₀ x,
      ih _ _ (actual_advance_nonnegativeDelay s hδ hD r c₀ x),Finset.sum_range_succ']
    have hA : centerBlockSurprisal P C B μ g e hδ hE s hD q (0*r) r c₀ x=
        centerSurprisal P C B μ g e hδ hE r c₀ (calendarPath g x) (flatLetters x) := by
      unfold centerBlockSurprisal
      rw [zero_mul,advance_zero s hδ hD c₀ hDelay x,unused_zero s hδ hD c₀ hDelay x]
      exact min_eq_right (centerSurprisal_le_word_budget P C B μ g e hδ hE r c₀ (calendarPath g x)
        (flatLetters x) hDelay (fun _=>rfl) q hq hq₁ hAtom)
    rw [show ((↑(0:ℕ):ℝ)*r)=0*r by simp,hA,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hTime : ((i+1:ℕ):ℝ)*r=r+(i:ℝ)*r := by rw [Nat.cast_succ]; ring
    rw [hTime,centerBlockSurprisal,centerBlockSurprisal]
    rw [advance_semigroup_pointwise s hδ hD r (mul_nonneg (Nat.cast_nonneg _) hr),
      unused_semigroup_pointwise s hδ hD r _ (mul_nonneg (Nat.cast_nonneg _) hr)]

end MultiplicativeConvolutions.CalendarSurprisalCodeSum
