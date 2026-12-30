module
public import CommutingLifts.PowerBridgeFactors

/-!
# Anticommuting operations with no division by differences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Lines

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  (z y a : ι → R) (F : Finset ι → R)

/-- Delete a specified index in the divided differential. -/
def down (i : ι) (F : Finset ι → R) (S : Finset ι) : R :=
  if i ∈ S then 0 else (y i * gap z i (insert i S)ᶜ) * F (insert i S)

/-- Insert a specified index in the complementary homotopy. -/
def up (i : ι) (F : Finset ι → R) (S : Finset ι) : R :=
  if i ∈ S then (a i * gap z i (S.erase i)) * F (S.erase i) else 0

theorem up_down (i : ι) (S : Finset ι) :
    down z y i (up z a i F) S + up z a i (down z y i F) S =
      a i * y i * derivative z i * F S := by
  by_cases h : i ∈ S
  · have hp := partition z i (S.erase i) (notMem_erase i S)
    rw [insert_erase h] at hp
    simp only [down, up, ite_eq_left h, ite_eq_right (notMem_erase i S), insert_erase h,
      zero_add, ← hp]
    ring
  · simp only [down, up, ite_eq_right h, ite_eq_left (mem_insert_self i S),
      erase_insert h, add_zero, ← partition z i S h]
    ring

theorem exchange {i j : ι} (h : i ≠ j) (S : Finset ι) :
    down z y i (up z a j F) S + up z a j (down z y i F) S = 0 := by
  by_cases hi : i ∈ S
  · simp [down, up, hi, h]
  by_cases hj : j ∈ S
  · have he : (insert i S).erase j = insert i (S.erase j) := by
      ext k
      by_cases e : k = i
      · subst k
        simp [h]
      · simp [e]
    have hgap : j ∉ (insert i S)ᶜ := by simp [hj]
    simp only [down, up, ite_eq_right hi, ite_eq_left hj, ite_eq_left (mem_insert_of_mem hj :
      j ∈ insert i S), he,
      show i ∉ S.erase j from fun e => hi (mem_of_mem_erase e), ite_false,
      outside_erase i j S h]
    rw [gap_insert _ _ _ _ hgap, gap_insert z j i (S.erase j) (by simp [hi])]
    ring
  · simp [down, up, hj, Ne.symm h]

theorem down_square (i : ι) (S : Finset ι) :
    down z y i (down z y i F) S = 0 := by
  simp [down]

theorem down_twice (i j : ι) (S : Finset ι) :
    down z y i (down z y j F) S + down z y j (down z y i F) S = 0 := by
  by_cases h : i = j
  · subst j
    simp [down_square]
  by_cases hi : i ∈ S
  · simp [down, hi]
  by_cases hj : j ∈ S
  · simp [down, hj]
  have h1 : (insert i S)ᶜ = insert j (insert i (insert j S))ᶜ := by
    rw [outside_insert i j S hj h, insert_comm j i]
  have h2 := outside_insert j i S hi (Ne.symm h)
  have ej : j ∉ (insert i (insert j S))ᶜ := by simp
  have ei : i ∉ (insert i (insert j S))ᶜ := by simp
  simp only [down, ite_eq_right hi, ite_eq_right hj, ite_eq_right (show i ∉ insert j S by simp [h, hi]),
    ite_eq_right (show j ∉ insert i S by simp [Ne.symm h, hj])]
  rw [insert_comm j i, h1, h2, gap_insert _ _ _ _ ej, gap_insert _ _ _ _ ei]
  ring

end Lines

end PowerBridge

end
end CommutingLifts
