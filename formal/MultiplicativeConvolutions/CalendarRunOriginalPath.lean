import MultiplicativeConvolutions.CalendarBlockEntropySum
import MultiplicativeConvolutions.ActualFreshCalendarAverage

/-! A finite succession of revealed-calendar blocks is exactly the
same physical renewal path, with its original letters and clock. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarRunOriginalPath

open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.CalendarBlockEntropySum
open scoped Classical

variable {I : Type*} {m : I→ℕ}
  (s : ∀ i,Fin (m i)→ℝ) {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j)

theorem stateCut_zero (c₀ : State I) (hDelay : ∀ i,0≤(c₀ i).1) (x : Path m) (i : I) :
    stateCut s hδ hD 0 c₀ x i=0 := by
  unfold stateCut firstCut
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  simpa only [zero_sub,elapsed,Finset.range_zero,Finset.sum_empty,neg_nonpos] using hDelay i

theorem advance_zero (c₀ : State I) (hDelay : ∀ i,0≤(c₀ i).1) (x : Path m) :
    advance s hδ hD 0 c₀ x=c₀ := by
  funext i
  rw [advance,stateCut_zero s hδ hD c₀ hDelay x i]
  simp [prefixSlope,elapsed]

theorem unused_zero (c₀ : State I) (hDelay : ∀ i,0≤(c₀ i).1) (x : Path m) :
    unused s hδ hD 0 c₀ x=x := by
  funext i j
  simp only [unused,stateCut_zero s hδ hD c₀ hDelay x i,zero_add]

theorem unused_semigroup_pointwise (t u : ℝ) (hu : 0≤u) (c₀ : State I) (x : Path m) :
    unused s hδ hD (t+u) c₀ x =
      unused s hδ hD u (advance s hδ hD t c₀ x) (unused s hδ hD t c₀ x) := by
  funext i j
  let k := stateCut s hδ hD t c₀ x i
  let l := stateCut s hδ hD u (advance s hδ hD t c₀ x) (unused s hδ hD t c₀ x) i
  have hCut : stateCut s hδ hD (t+u) c₀ x i=k+l :=
    (actual_signed_state_semigroup (s i) hδ (hD i) (x i) (c₀ i).2 (c₀ i).1 t hu).1
  change x i (stateCut s hδ hD (t+u) c₀ x i+j)=x i (k+(l+j))
  rw [hCut,Nat.add_assoc]

variable {V : I→Type*} (g : ∀ i,Fin (m i)→V i) (e σ : ∀ i,V i→ℝ) (hE : ∀ i l,δ≤e i l)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  [∀ i,NeZero (m i)]

omit [∀ i,NeZero (m i)] in
include hde hs in
theorem calendarRun_actual_path (r : ℝ) (hr : 0≤r) (N : ℕ) :
    ∀ (c₀ : State I) (x : Path m), (∀ i,0≤(c₀ i).1) →
      calendarRun e σ hδ hE r N (c₀,calendarPath g x)=
        (advance s hδ hD ((N:ℝ)*r) c₀ x,calendarPath g (unused s hδ hD ((N:ℝ)*r) c₀ x)) := by
  induction N with
  | zero =>
    intro c₀ x hDelay
    simp only [calendarRun,Nat.cast_zero,zero_mul,advance_zero s hδ hD c₀ hDelay x,unused_zero s hδ hD c₀ hDelay x]
  | succ N ih =>
    intro c₀ x hDelay
    change calendarRun e σ hδ hE r N (calendarStep e σ hδ hE r (c₀,calendarPath g x))=_
    have hStep : calendarStep e σ hδ hE r (c₀,calendarPath g x) =
        (advance s hδ hD r c₀ x,calendarPath g (unused s hδ hD r c₀ x)) :=
      next_state_tail_calendar_exact g s e σ hde hs hδ hD hE r c₀ x
    rw [hStep,ih _ _ (actual_advance_nonnegativeDelay s hδ hD r c₀ x),
      Nat.cast_succ,add_mul,one_mul,add_comm ((N:ℝ)*r) r]
    have hu : 0≤(N:ℝ)*r := mul_nonneg (by positivity) hr
    rw [advance_semigroup_pointwise s hδ hD r hu,unused_semigroup_pointwise s hδ hD r _ hu]

end MultiplicativeConvolutions.CalendarRunOriginalPath
