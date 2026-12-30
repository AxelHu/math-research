module
public import CommutingLifts.FusionCharactersBallot

/-!
# A single triangular propagation argument for existence and uniqueness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- Local exchange along a square. X and Y may encode either constraints
on strip edges, or agreement of two grids at both ends of the edge. -/
def Exchange (n : ℕ) (X Y : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃i j⦄, j ≤ i → i < n →
    (X i j ∧ Y (i+1) j ↔ Y i j ∧ X i (j+1))

namespace Exchange
variable {n : ℕ} {X Y : ℕ → ℕ → Prop} (e : Exchange n X Y)
include e

theorem from_seam (d : ∀ i < n, X i i ∧ Y (i+1) i)
    (i j : ℕ) (hj : j ≤ i) (hi : i < n) : X i j ∧ Y (i+1) j := by
  induction h : i - j generalizing i j with
  | zero =>
    have he : j = i := by omega
    rw [he]
    exact d i hi
  | succ k ih =>
    refine (e hj hi).mpr ⟨?_, ?_⟩
    · have a := (ih (i-1) j (by omega) (by omega) (by omega)).2
      rwa [show i-1+1=i by omega] at a
    · exact (ih i (j+1) (by omega) hi (by omega)).1

theorem from_sides (d : ∀ i < n, X i 0 ∧ Y n i)
    (i j : ℕ) (hj : j ≤ i) (hi : i < n) : X i j ∧ Y (i+1) j := by
  induction h : n - (i+1) + j generalizing i j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [show i+1 = n by omega]
    exact ⟨(d i hi).1, (d 0 (by omega)).2⟩
  | succ k ih =>
    constructor
    · cases j with
      | zero => exact (d i hi).1
      | succ j =>
        exact ((e (by omega : j ≤ i) hi).mp
          (ih i j (by omega) hi (by omega))).2
    · by_cases htop : i+1 = n
      · rw [htop]
        exact (d j (by omega)).2
      · exact ((e (by omega : j ≤ i+1) (by omega)).mp
          (ih (i+1) j (by omega) (by omega) (by omega))).1

theorem equivalence :
    (∀ i < n, X i i ∧ Y (i+1) i) ↔ ∀ i < n, X i 0 ∧ Y n i := by
  constructor
  · intro d i hi
    refine ⟨(e.from_seam d i 0 (by omega) hi).1, ?_⟩
    have a := (e.from_seam d (n-1) i (by omega) (by omega)).2
    rwa [show n-1+1=n by omega] at a
  · exact fun d i hi => e.from_sides d i i le_rfl hi

end Exchange

end FusionCharacters

end
end CommutingLifts
