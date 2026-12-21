import CutOverlaps.Guards

/-! Building the actual sequence of reports from coarse targets,
guard spellings, and a finite product partition of one target. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Tower
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {n : ℕ} {B : ℕ → Type*} (q : Tower A n B)

def initial (r s k : ℕ) : Cells (Path A) :=
  (Cells.list (fun j : ℕ => q.observe r ((j:ℤ)*s)) k).pair
    (Cells.list (Cells.guard n s) (k-1))

def history (r s k : ℕ) (P : Cells (Path A)) (i : ℕ) :=
  (q.initial r s k).pair (Cells.list
    (fun j : ℕ => P.pull (shift ((j:ℤ)*s)) (measurable_shift _)) i)

theorem history_zero (r s k : ℕ) (P : Cells (Path A)) :
    q.history r s k P 0 = q.initial r s k := by
  apply Cells.ext
  intro x
  ext y
  exact ⟨fun h => h.1,fun h => ⟨h,mem_list.mpr (fun _ hi => (Nat.not_lt_zero _ hi).elim)⟩⟩

theorem initial_sees {s : ℕ} (hs : n ≤ s) (r k i : ℕ) :
    q.sees r ((i:ℤ)*s) (q.initial r s k) := by
  intro x y rest coarse
  constructor
  · refine mem_list.mpr fun j _ => ?_
    by_cases e : i = j
    · subst j
      have z : ∀ w : Path A, shift ((i:ℤ)*s) (shift (-((i:ℤ)*s)) w) = w := by
        intro w
        rw [shift_twice,neg_add_cancel]
        funext l
        simp [shift]
      change shift ((i:ℤ)*s) (shift (-((i:ℤ)*s)) y) ∈
        (q.reading r).atPoint (shift ((i:ℤ)*s) (shift (-((i:ℤ)*s)) x))
      rw [z,z]
      exact coarse
    exact congrArg (q.label r) (target_fixed rest hs e)
  · exact mem_list.mpr fun j _ => guard_fixed rest hs i j

theorem history_sees {s : ℕ} (hs : n ≤ s) (r k i : ℕ) {P : Cells (Path A)}
    (localP : ∀ x y, block 0 n y = block 0 n x → y ∈ P.atPoint x) :
    q.sees r ((i:ℤ)*s) (q.history r s k P i) := by
  intro x y rest coarse
  exact ⟨q.initial_sees hs r k i x y rest coarse,
    mem_list.mpr fun j hj => localP _ _ (target_fixed rest hs (ne_of_gt hj))⟩

def plan (r s k : ℕ) (P Z : Cells (Path A)) (hs : n ≤ s)
    (localP : ∀ x y, block 0 n y = block 0 n x → y ∈ P.atPoint x)
    (resolves : P.refines (q.reading (r+1))) : Reports q r s k where
  tree := Z
  history := q.history r s k P
  coarse := by
    intro i hi x y h
    exact mem_list.mp h.1.1 i hi
  past := by
    intro i _ x y h
    exact ⟨h.1,h.2.1⟩
  fine := by
    intro i _ x y h
    exact resolves _ h.2.2
  view i _ := q.history_sees hs r k i localP

end CutOverlaps.Tower
