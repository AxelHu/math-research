import MultiplicativeConvolutions.OriginalCalendarCenterDrift
import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! The realized entropy of one clock block is already measurable
after that block stops. Longer unobserved calendars cannot change it. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCenterReadingAdapted

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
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
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j))

omit [Fintype I] [∀ i,NeZero (m i)] in
theorem actual_stateCut_add (c₀ : State I) (x : Path m) (t u : ℝ) (hu : 0≤u) (i : I) :
    stateCut s hδ hD (t+u) c₀ x i =
      stateCut s hδ hD t c₀ x i+stateCut s hδ hD u
        (advance s hδ hD t c₀ x) (unused s hδ hD t c₀ x) i :=
  (actual_signed_state_semigroup (s i) hδ (hD i) (x i) (c₀ i).2 (c₀ i).1 t hu).1

theorem stateCut_eq_key_length (c₀ : State I) (x : Path m) (t : ℝ) (i : I) :
    stateCut s hδ hD t c₀ x i=(key s hδ hD c₀ t x i).1.val :=
  cell_cut_eq (clockDuration (s i)) hδ (hD i)
    ((Finset.mem_filter.mp (key_spec s hδ hD c₀ t x).1).2 i)
    ((key_spec s hδ hD c₀ t x).2 i (mem_univ i))

omit [Fintype I] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
include hde in
theorem calCut_actual_calendarPath (c₀ : State I) (x : Path m) (t : ℝ) (i : I) :
    calCut e hδ hE t (fun j=>(c₀ j).1) (calendarPath g x) i =
      stateCut s hδ hD t c₀ x i := by
  exact (firstCut_eq_of_letterwise (clockDuration (s i)) (e i) (x i)
    (fun j=>g i (x i j)) hδ (hD i) (hE i) (fun j=>hde i _) _).symm

set_option maxHeartbeats 1600000 in
include hde in
theorem centerBlockReading_adapted (t u : ℝ) (hu : 0≤u) (c₀ : State I) :
    Measurable[stopSigma s hδ hD c₀ (t+u)] (centerBlockReading P C B μ g e hδ hE s hD t u c₀) := by
  let Z := centerBlockReading P C B μ g e hδ hE s hD t u c₀
  let F (w : keys (δ:=δ) (n:=m) c₀ (t+u)) := Z (fun i=>extend (w i))
  have hF : @Measurable _ _ ⊤ inferInstance F := fun _ _=>trivial
  have hEq : Z=F ∘ key s hδ hD c₀ (t+u) := by
    funext x
    let w := key s hδ hD c₀ (t+u) x
    let y : Path m := fun i=>extend (w i)
    have hEx : key s hδ hD c₀ t x=key s hδ hD c₀ t y :=
      earlier_key_eq_extend_later s hδ hD c₀ x (by linarith only [hu])
    have hState : advance s hδ hD t c₀ x=advance s hδ hD t c₀ y := by
      have hx := key_spec s hδ hD c₀ t x
      have hy := key_spec s hδ hD c₀ t y
      have H₁ := (same_state_on_key s hδ hD t c₀ hx.1 hx.2).1
      have H₂ := (same_state_on_key s hδ hD t c₀ hy.1 hy.2).1
      rw [hEx] at H₁
      exact H₁.trans H₂.symm
    let c₁ := advance s hδ hD t c₀ x
    let left := calendarPath g (unused s hδ hD t c₀ x)
    let right := calendarPath g (unused s hδ hD t c₀ y)
    change centerCalEntropy P C B μ g e hδ hE u (advance s hδ hD t c₀ x) left=
      centerCalEntropy P C B μ g e hδ hE u (advance s hδ hD t c₀ y) right
    rw [←hState]
    apply centerCalEntropy_depends_only_prefix
    intro i j hj
    have hK : stateCut s hδ hD t c₀ x i=stateCut s hδ hD t c₀ y i := by
      rw [stateCut_eq_key_length,stateCut_eq_key_length,hEx]
    have hK₁ := actual_stateCut_add (s:=s) hδ hD c₀ x t u hu i
    have hj₁ : j<stateCut s hδ hD u c₁ (unused s hδ hD t c₀ x) i :=
      hj.trans_le (calCut_actual_calendarPath g e hδ hE s hD hde c₁ (unused s hδ hD t c₀ x) u i).le
    have hx := key_spec s hδ hD c₀ (t+u) x
    have hi : stateCut s hδ hD t c₀ x i+j<(w i).1.val := by
      unfold w
      rw [←stateCut_eq_key_length (s:=s) hδ hD c₀ x (t+u) i,hK₁]
      exact Nat.add_lt_add_left hj₁ _
    have hxY : x i (stateCut s hδ hD t c₀ x i+j)=y i (stateCut s hδ hD t c₀ x i+j) := by
      change _=extend (w i) (stateCut s hδ hD t c₀ x i+j)
      rw [StoppedCylinders.extend,dif_pos hi]
      exact ((mem_cell_iff (w i).2 (x i)).mp (hx.2 i (mem_univ i)) ⟨_,hi⟩)
    change g i (x i (stateCut s hδ hD t c₀ x i+j))=
      g i (y i (stateCut s hδ hD t c₀ y i+j))
    rw [←hK,hxY]
  change Measurable[stopSigma s hδ hD c₀ (t+u)] Z
  rw [hEq]
  exact hF.comp (Measurable.of_comap_le le_rfl)

end MultiplicativeConvolutions.OriginalCenterReadingAdapted
