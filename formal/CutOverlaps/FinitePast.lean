import CutOverlaps.GridDirections

/-! The finite past before a sequence of successive letters.
At time i the history contains exactly the coordinates in
[-m,i). It is the translate by i of an ordinary past of size m+i. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {x y : Path A} {m i : ℕ}

def moved (P : Cells (Path A)) (i : ℕ) := P.pull (shift i) (measurable_shift _)

def letter (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] :
    Cells (Path A) :=
  byLabel (fun x : Path A => x 0) (fun a =>
    (show Measurable (fun x : Path A => x 0) from measurable_pi_apply 0)
      (measurableSet_singleton a))
    (finite_univ.subset (subset_univ _))

def history (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (m i : ℕ) := (words A (m+i)).pull (shift (-(m:ℤ))) (measurable_shift _)

abbrev past (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (m : ℕ) := history A m 0

theorem mem_history :
    y ∈ (history A m i).atPoint x ↔ ∀ t : ℤ, -(m:ℤ) ≤ t → t < (i:ℤ) → y t = x t := by
  change block 0 (m+i) (shift (-(m:ℤ)) y) = block 0 (m+i) (shift (-(m:ℤ)) x) ↔ _
  constructor
  · intro eq t lo hi
    let j : Fin (m+i) := ⟨(t+m).toNat,by omega⟩
    have h := congrFun eq j
    change y ((0:ℤ) + j.val + -m) = x ((0:ℤ) + j.val + -m) at h
    have a : (0:ℤ) + j.val + -m = t := by dsimp [j]; omega
    rwa [a] at h
  intro h
  funext j
  exact h ((0:ℤ) + j.val + -m) (by omega) (by omega)

theorem mem_letter : y ∈ (moved (letter A) i).atPoint x ↔ y i = x i := by
  change y ((0:ℤ) + i) = x ((0:ℤ) + i) ↔ _
  rw [zero_add]

theorem history_next (m i : ℕ) :
    history A m (i+1) = (history A m i).pair (moved (letter A) i) := by
  apply Cells.ext
  intro x
  ext y
  change _ ↔ (y ∈ (history A m i).atPoint x ∧ y ∈ (moved (letter A) i).atPoint x)
  rw [mem_history,mem_history,mem_letter]
  constructor
  · exact fun h => ⟨fun t a b => h t a (by omega),h i (by omega) (by omega)⟩
  intro h t lo hi
  rcases lt_or_eq_of_le (show t ≤ (i:ℤ) by omega) with l|rfl
  · exact h.1 _ lo l
  exact h.2

theorem history_time (m i : ℕ) :
    history A m i = moved (past A (m+i)) i := by
  have eq (z : Path A) : shift (-((m+i:ℕ):ℤ)) (shift i z) = shift (-(m:ℤ)) z := by
    funext j
    simp only [shift]
    rw [show j + -((m+i:ℕ):ℤ) + i = j + -m by omega]
  apply Cells.ext
  intro x
  ext y
  change block 0 (m+i) (shift (-(m:ℤ)) y) = block 0 (m+i) (shift (-(m:ℤ)) x) ↔
    block 0 (m+i+0) (shift (-((m+i:ℕ):ℤ)) (shift i y)) =
    block 0 (m+i+0) (shift (-((m+i:ℕ):ℤ)) (shift i x))
  rw [eq,eq,Nat.add_zero]

theorem past_refines {n : ℕ} (h : m ≤ n) : (past A n).refines (past A m) := by
  intro x y same
  exact mem_history.mpr fun t lo hi => mem_history.mp same t (by omega) hi

theorem past_earlier (m : ℕ) (x : Path A) : earlier ((past A m).atPoint x) := by
  intro y z h
  rw [mem_history,mem_history]
  exact ⟨fun a t l r => (h t (by omega)).symm.trans (a t l r),
    fun a t l r => (h t (by omega)).trans (a t l r)⟩

theorem history_reads (m b n : ℕ) :
    (history A m (b+n)).refines ((words A b).pair (continuation A b n)) := by
  intro x y h
  have same := mem_history.mp h
  constructor
  · change block 0 b y = block 0 b x
    funext j
    exact same ((0:ℤ)+j.val) (by omega) (by omega)
  change block b n y = block b n x
  funext j
  exact same ((b:ℤ)+j.val) (by omega) (by omega)

end CutOverlaps.Grid
