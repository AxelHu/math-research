module
public import CommutingLifts.FusionCharactersGrid

/-!
# Transport of the two ballot tests to opposite sides of the square
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

def Tiled (n : ℕ) (T : Grid) : Prop :=
  ∀ ⦃i j⦄, i < n → j < n → Tile T i j

def TestA (T : Grid) (i j : ℕ) := Ballot (T i j) (T (i+1) j) (T (i+2) j)
def TestB (T : Grid) (i j : ℕ) := Ballot (T i j) (T i (j+1)) (T i (j+2))

namespace Tiled

variable {n : ℕ} {T : Grid} (h : Tiled n T) {i j : ℕ}
include h

theorem across (hi : i+1 < n) (hj : j < n) :
    TestA T i (j+1) ↔ TestA T i j := by
  have e := ballot_move (T i j) (T (i+1) j) (T (i+2) j) (T (i+2) (j+1))
  have a := h hi hj
  have b := h (show i < n by omega) hj
  unfold Tile at a b
  rw [← a, ← b] at e
  exact e

theorem down (hi : i < n) (hj : j+1 < n) :
    TestB T (i+1) j ↔ TestB T i j := by
  have e := ballot_move (T i j) (T i (j+1)) (T i (j+2)) (T (i+1) (j+2))
  rw [← (h hi hj).flip, ← (h hi (show j < n by omega)).flip] at e
  exact e

theorem along_A (hi : i+1 < n) (hj : j ≤ n) :
    TestA T i j ↔ TestA T i 0 := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih =>
    exact (h.across hi (by omega)).trans (ih (by omega))

theorem along_B (hi : i ≤ n) (hj : j+1 < n) :
    TestB T i j ↔ TestB T 0 j := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    exact (h.down (by omega) hj).trans (ih (by omega))

end Tiled

def Paired (l u : Path) (i : ℕ) : Prop :=
  Ballot (mirror l u i) (l (i+1)) (u (i+1)) ∧
  Ballot (u i) (l (i+1)) (mirror l u (i+1))

def diag (T : Grid) : Path := fun i => T i i
def seam (T : Grid) : Path := fun i => T (i+1) i

theorem Tiled.paired {n : ℕ} {T : Grid} (h : Tiled n T) {i : ℕ} (hi : i+1 < n) :
    Paired (diag T) (seam T) i ↔ TestA T i 0 ∧ TestB T n i := by
  have em (j : ℕ) (hj : j < n) : mirror (diag T) (seam T) j = T j (j+1) :=
    (show T j (j+1) = _ from h hj hj).symm
  rw [Paired, em i (by omega), em _ hi]
  exact and_congr (h.along_A hi (by omega : i+1 ≤ n))
    ((h.along_B (by omega : i+1 ≤ n) hi).trans (h.along_B le_rfl hi).symm)

theorem diagonal_tiled (l u : Path) (n : ℕ) : Tiled n (diagonal l u) :=
  fun {_ _} _ _ => diagonal_tile l u _ _

theorem separate_tiled (A B : Path) (n : ℕ) : Tiled n (separate A B n) :=
  fun {_ _} hi _ => separate_tile A B hi _

end FusionCharacters

end
end CommutingLifts
