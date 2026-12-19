import MultiplicativeConvolutions.OriginalCenterReadingAdapted
import MultiplicativeConvolutions.OriginalCenterSurprisalMean
import MultiplicativeConvolutions.CenterSurprisalPrefix
import MultiplicativeConvolutions.OriginalCalendarCenterDrift
import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! The realized entropy of one clock block is already measurable
after that block stops. Longer unobserved calendars cannot change it. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCenterSurprisalAdapted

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
open MultiplicativeConvolutions.OriginalCenterReadingAdapted
open MultiplicativeConvolutions.OriginalCenterSurprisalMean
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.CenterSurprisalPrefix
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j))


def centerBlockSurprisal (q t u : ℝ) (c₀ : State I) (x : Path m) : ℝ :=
  truncatedCenterSurprisal P C B μ g e hδ hE q u (advance s hδ hD t c₀ x)
    (calendarPath g (unused s hδ hD t c₀ x)) (flatLetters (unused s hδ hD t c₀ x))

set_option maxHeartbeats 1650000 in
include hde in
theorem centerBlockSurprisal_adapted (q t u : ℝ) (hu : 0≤u) (c₀ : State I) :
    Measurable[stopSigma s hδ hD c₀ (t+u)] (centerBlockSurprisal P C B μ g e hδ hE s hD q t u c₀) := by
  let Z := centerBlockSurprisal P C B μ g e hδ hE s hD q t u c₀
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
    have hWords : ∀ i j,j<calCut e hδ hE u (fun a=>(c₁ a).1) left i→
        flatLetters (unused s hδ hD t c₀ x) (i,j)=flatLetters (unused s hδ hD t c₀ y) (i,j) := by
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
      change x i (stateCut s hδ hD t c₀ x i+j)=y i (stateCut s hδ hD t c₀ y i+j)
      rw [←hK,hxY]
    have hCal : ∀ i j,j<calCut e hδ hE u (fun a=>(c₁ a).1) left i→left (i,j)=right (i,j) := by
      intro i j hj
      exact congrArg (g i) (hWords i j hj)
    change truncatedCenterSurprisal P C B μ g e hδ hE q u (advance s hδ hD t c₀ x) left
      (flatLetters (unused s hδ hD t c₀ x))=
        truncatedCenterSurprisal P C B μ g e hδ hE q u (advance s hδ hD t c₀ y) right
          (flatLetters (unused s hδ hD t c₀ y))
    rw [←hState]
    unfold truncatedCenterSurprisal
    rw [centerSurprisal_depends_on_prefix P C B μ g e hδ hE u c₁ left right _ _ hCal hWords]
  change Measurable[stopSigma s hδ hD c₀ (t+u)] Z
  rw [hEq]
  exact hF.comp (Measurable.of_comap_le le_rfl)

end MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
