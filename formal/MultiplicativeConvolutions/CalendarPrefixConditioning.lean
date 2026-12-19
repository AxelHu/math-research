import MultiplicativeConvolutions.IndependentStoppedTails
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Conditioning a finite original word on the entire infinite
revealed calendar: the unknown future labels contribute the same
independent factor to every compatible finite word. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarPrefixConditioning
open Set Finset MeasureTheory
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.IndependentStoppedTails
open scoped ENNReal

variable {m n : ℕ} {L : Type*} [MeasurableSpace L]

def calendar (g : Fin m→L) (x : ℕ→Fin m) : ℕ→L := fun j=>g (x j)

def appendLabel (p : Fin n→L) (y : ℕ→L) (j : ℕ) : L :=
  if h : j<n then p ⟨j,h⟩ else y (j-n)

theorem measurable_calendar (g : Fin m→L) : Measurable (calendar g) :=
  measurable_pi_lambda _ (fun j=>(measurable_of_countable g).comp (measurable_pi_apply j))

theorem measurable_appendLabel (p : Fin n→L) : Measurable (appendLabel p) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j<n
  · simpa only [appendLabel,dif_pos h] using
      (measurable_const (a:=p ⟨j,h⟩) : Measurable (fun _ : ℕ→L=>p ⟨j,h⟩))
  · simpa only [appendLabel,dif_neg h] using (measurable_pi_apply (j-n) (X:=fun _ : ℕ=>L))

omit [MeasurableSpace L] in
theorem calendar_appendKey_of_mem_cell (g : Fin m→L) {w : Fin n→Fin m} {x : ℕ→Fin m}
    (hx : x∈cell w) :
    appendLabel (fun i=>g (w i)) (calendar g (keyTail n x))=calendar g x := by
  funext j
  by_cases h : j<n
  · rw [appendLabel,dif_pos h,calendar,←(mem_cell_iff w x).mp hx ⟨j,h⟩]
  · simp only [appendLabel,dif_neg h,calendar,keyTail,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

def tailEvent (g : Fin m→L) (p : Fin n→L) (A : Set (ℕ→L)) : Set (ℕ→Fin m) :=
  (fun x=>appendLabel p (calendar g x)) ⁻¹' A

theorem measurable_tailEvent (g : Fin m→L) (p : Fin n→L) {A : Set (ℕ→L)}
    (hA : MeasurableSet A) : MeasurableSet (tailEvent g p A) :=
  ((measurable_appendLabel p).comp (measurable_calendar g)) hA

theorem actual_word_calendar_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (g : Fin m→L) (w : Fin n→Fin m) {A : Set (ℕ→L)} (hA : MeasurableSet A) :
    law μ (cell w ∩ calendar g ⁻¹' A) =
      law μ (cell w)*law μ (tailEvent g (fun i=>g (w i)) A) := by
  have H : cell w ∩ calendar g ⁻¹' A=
      cell w ∩ keyTail n ⁻¹' (tailEvent g (fun i=>g (w i)) A) := by
    ext x
    constructor <;> rintro ⟨hx,hx'⟩ <;> refine ⟨hx,?_⟩
    · change appendLabel (fun i=>g (w i)) (calendar g (keyTail n x))∈A
      rwa [calendar_appendKey_of_mem_cell g hx]
    · change appendLabel (fun i=>g (w i)) (calendar g (keyTail n x))∈A at hx'
      change calendar g x∈A
      rwa [calendar_appendKey_of_mem_cell g hx] at hx'
  rw [H,stopped_cell_tail_mass μ w (measurable_tailEvent g _ hA)]

theorem cell_family_disjoint :
    Pairwise (fun w v : Fin n→Fin m=>Disjoint (cell w) (cell v)) := by
  intro w v h
  apply Set.disjoint_left.mpr
  intro x hw hv
  apply h
  funext i
  exact ((mem_cell_iff w x).mp hw i).symm.trans ((mem_cell_iff v x).mp hv i)

theorem cell_family_covers : (⋃ w : Fin n→Fin m,cell w)=Set.univ :=
  Set.eq_univ_of_forall (fun x=>Set.mem_iUnion.mpr ⟨fun i=>x i,(mem_cell_iff _ x).mpr (fun _=>rfl)⟩)

end MultiplicativeConvolutions.CalendarPrefixConditioning
