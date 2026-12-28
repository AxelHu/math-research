module
public import CommutingLifts.CollisionsRectPredecessor

/-!
# Matrix paths give the integral Schur polynomial and the rectangle complement rule
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


theorem walk_value (x : Fin n → R) {v : Shape b c} (hv : Valid n v) :
    walk b c x 0 v = value x (crop n v) := by
  induction n generalizing v with
  | zero =>
    have he : crop 0 v = 0 := Subsingleton.elim _ _
    have h : v = 0 := determined hv.2 legal_zero.2 (Subsingleton.elim _ _)
    rw [he,h,no_steps,Matrix.one_apply_eq,value_zero]
  | succ n ih =>
    rw [restrict_walk,branch x (crop_mono v hv.1)]
    refine sum_bij (fun u _ => crop n u) ?_ ?_ ?_ ?_
    · intro u hu
      exact (mem_filter.mp hu).2.2.between
    · intro u hu w hw he
      exact determined (mem_filter.mp hu).2.1.2 (mem_filter.mp hw).2.1.2 he
    · intro a ha
      obtain ⟨u,hu,hv,he⟩ := predecessor hv a ha
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu,hv⟩,he⟩
    · intro u hu
      have h := (mem_filter.mp hu).2.1
      rw [ih _ h,mass_crop v hv.2,mass_crop u h.2]

def rectangle (b c n : ℕ) := crop n (full b c)

theorem full_value (x : Fin n → R) (h : b ≤ n) :
    walk b c x 0 (full b c) = value x (rectangle b c n) :=
  walk_value x ⟨fun _ _ _ => le_rfl,fits_height _ h⟩

theorem rect_entry (i : Fin n) : rectangle b c n i = if i.val < b then c else 0 := by
  simp [rectangle,crop,width,full]

theorem rect_mono : Antitone (rectangle b c n) :=
  crop_mono _ (fun _ _ _ => le_rfl)

def fits_both (n r : ℕ) (u : Shape b c) := Valid n u ∧ Valid r (flipShape u)

def parts (b c n r : ℕ) := univ.filter (fits_both (b := b) (c := c) n r)

/-- The complement is rotated and the second alphabet is reversed.
Symmetry of the bialternant removes the latter reversal. -/
theorem complement_sum (x : Fin (n+r) → R) :
    walk b c x 0 (full b c) =
    ∑ u ∈ parts b c n r, value (x ∘ Fin.castAdd r) (crop n u) *
      value (x ∘ Fin.natAdd n) (crop r (flipShape u)) := by
  rw [separate,parts,sum_filter]
  apply sum_congr rfl
  intro u _
  split
  · rename_i h
    rw [walk_value _ h.1,walk_value _ h.2]
    exact congrArg (_ * ·) (symmetric_value _ _ Fin.revPerm)
  · rename_i h
    by_cases hu : Valid n u
    · have hv : ¬Valid r (flipShape u) := fun hv => h ⟨hu,hv⟩
      rw [not_ne_iff.mp (mt (walk_valid _) hv),mul_zero]
    · rw [not_ne_iff.mp (mt (walk_valid _) hu),zero_mul]

end Rect

end Collisions

end
end CommutingLifts
