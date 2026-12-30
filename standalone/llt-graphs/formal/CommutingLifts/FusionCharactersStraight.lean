module
public import CommutingLifts.FusionCharactersShuffle

/-!
# Ballot straight tableaux are forced row by row
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- Nonnegative weakly decreasing rows with trailing zeros. -/
structure Shape (n : ℕ) (α : Row) : Prop where
  pos : ∀ j, 0 ≤ α j
  dec : ∀ j, α (j+1) ≤ α j
  tail : ∀ j ≥ n, α j = 0

/-- Straight tableau with row i filled by letter i. -/
def straight (α : Row) : Path := fun i j => if j < i then α j else 0

variable {n i j : ℕ} {α β ν x y : Row}

theorem mass_straight (α : Row) (i j : ℕ) :
    mass (straight α i) (straight α (i+1)) j = if i < j then α i else 0 := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [mass_succ, ih]
    unfold straight
    rcases lt_trichotomy i j with h | rfl | h
    · simp [show ¬j < i+1 by omega, show ¬j < i by omega, h, show i < j+1 by omega]
    · simp
    · simp [h, show j < i+1 by omega, show ¬i < j+1 by omega, show ¬i < j by omega]

theorem Step.pos_mass {m r} (h : Step m r x y) (j : ℕ) : 0 ≤ mass x y j := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [mass_succ]
    have e := (h.hor j).1
    omega

theorem straight_unique (p : Ordered n n α β ν) (i : ℕ) (hi : i ≤ n) :
    p.A i = straight α i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
     rw [p.start]
     ext j
     simp [straight]
    | succ i =>
     have prev := ih i (by omega) (by omega)
     have a := (p.steps i hi).1
     have off (j : ℕ) (hj : j ≠ i) : p.A (i+1) j = p.A i j := by
       have lo := (a.hor j).1
       rcases lt_or_gt_of_ne hj with h | h
       · cases i with
         | zero => omega
         | succ k =>
           have t := (p.tests k hi).1 j
           unfold excess at t
           rw [show k+2 = k+1+1 by rfl, mass_succ, prev, ih k (by omega) (by omega)] at t
           have pe := (p.steps (k+1) hi).1.pos_mass j
           rw [prev] at pe
           rw [mass_straight, ite_eq_right (by omega : ¬k < j)] at t
           rw [prev] at lo ⊢
           omega
       · cases j with
         | zero => omega
         | succ k =>
           have up := (a.hor k).2
           rw [prev] at up lo ⊢
           simp only [straight, ite_eq_right (by omega : ¬k < i),
             ite_eq_right (by omega : ¬k+1 < i)] at up lo ⊢
           omega
     have at_i : p.A (i+1) i = α i := by
       have size := a.size
       unfold mass at size
       rw [sum_eq_single_of_mem i (mem_range.mpr hi) (by
         intro j _ h
         rw [off j h, sub_self]), prev] at size
       simpa [straight] using size
     ext j
     rcases eq_or_ne j i with rfl | h
     · simpa [straight] using at_i
     rw [off j h, prev]
     simp only [straight, show j < i+1 ↔ j < i by omega]

end FusionCharacters

end
end CommutingLifts
