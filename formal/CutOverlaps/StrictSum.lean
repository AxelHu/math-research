import CutOverlaps.Report
import CutOverlaps.Strict

/-! Passing the exterior-conditioned chain rule to the exact sum
over strict refinements. Inactive levels have zero entropy. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps

namespace Cells

variable {A : Type*} [MeasurableSpace A]

theorem outside_zero (p : Process A) (n : ℕ) {X C : Cells (Path A)}
    (h : C.refines X) : outside p n X C = 0 := by
  refine le_antisymm ?_ (outside_nonneg p n X C)
  let F := trivialCells A
  have f : exterior n F := fun _ _ _ => mem_univ _
  refine (outside_le p n X C f).trans_eq ?_
  have e : (C.pair F).pair X = C.pair F :=
    Cells.ext fun x => inter_eq_left.mpr (((C.fst F).trans h) x)
  simp only [entropy,score,e,sub_self,integral_zero]

end Cells

namespace Tower

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {n : ℕ} {B : ℕ → Type*} (q : Tower A n B) (p : Process A)

def active (m : ℕ) := (Finset.range m).filter q.splits

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem active_strict (m : ℕ) : ∀ i ∈ q.active m, q.splits i :=
  fun _ h => (Finset.mem_filter.mp h).2

theorem no_split {i : ℕ} (h : ¬ q.splits i) : q.outsideStep p i = 0 := by
  apply Cells.outside_zero
  intro x y he
  exact not_not.mp fun ne => h ⟨block 0 n y,block 0 n x,he,ne⟩

theorem refines_first (m : ℕ) : (q.reading m).refines (q.reading 0) := by
  induction m with
  | zero => exact fun _ => Subset.rfl
  | succ m ih => exact (q.reading_refines m).trans ih

theorem strict_sum (m : ℕ) :
    (∑ i ∈ q.active m, q.outsideStep p i) =
      Cells.outside p n (q.reading m) (q.reading 0) := by
  have eq : (∑ i ∈ q.active m, q.outsideStep p i) =
      ∑ i ∈ Finset.range m, q.outsideStep p i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    exact fun i hi ne => q.no_split p (fun h => ne (Finset.mem_filter.mpr ⟨hi,h⟩))
  rw [eq]
  clear eq
  induction m with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact (Cells.outside_zero p n (fun _ => Subset.rfl)).symm
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Cells.outside_chain p n
      (q.reading_refines m) (q.refines_first m)]
    rfl

end Tower
end CutOverlaps
