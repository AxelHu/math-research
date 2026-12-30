module
public import CommutingLifts.SpringerCutsAtoms

/-!
# Binary runs and the untied interval bijection
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Atoms
variable {r : ℕ}

/-- Words are read from the final bit back to the distinguished initial one.
The empty word is the unit needed for the composition convention. -/
def Initial : List Bool → Prop
  | [] => True
  | b :: w => Initial w ∧ (w = [] → b = true)

def run : List Bool → ℕ
  | [] => 0
  | true :: w => run w + 1
  | false :: _ => 0

def Capped (r : ℕ) : List Bool → Prop
  | [] => True
  | b :: w => run (b :: w) < r ∧ Capped r w

def read : List Bool → List ℕ
  | [] => []
  | false :: w => 1 :: read w
  | true :: w => bump 1 (read w)

def write : List ℕ → List Bool
  | [] => []
  | a :: t => List.replicate (a-1) true ++ (decide (t = [])) :: write t

@[simp] lemma read_nil (w : List Bool) : read w = [] ↔ w = [] := by
  cases w with
  | nil => simp [read]
  | cons b w =>
    cases b
    · simp [read]
    · rw [read]
      cases read w <;> simp [bump]

lemma head_count {w : List Bool} (hw : Initial w) {a : ℕ} {t : List ℕ}
    (e : read w = a :: t) : a = run w + if t = [] then 0 else 1 := by
  induction w generalizing a t with
  | nil => simp [read] at e
  | cons b w ih =>
    rw [Initial] at hw
    cases b with
    | false =>
      have ne : w ≠ [] := fun z => by simpa using hw.2 z
      simp only [read, List.cons.injEq] at e
      rw [← e.1, ← e.2]
      simp [ne, run]
    | true =>
      rw [read] at e
      cases f : read w with
      | nil =>
        have := (read_nil w).mp f
        subst w
        simp [bump, read] at e
        simp [run, ← e.1, ← e.2]
      | cons u s =>
        have eq := ih hw.1 f
        rw [f, bump, List.cons.injEq] at e
        rw [← e.1, ← e.2, run, eq]
        omega

lemma head_pos {w : List Bool} {a : ℕ} {t : List ℕ} (h : read w = a :: t) :
    0 < a := by
  cases w with
  | nil => simp [read] at h
  | cons b w =>
    cases b with
    | false => simp [read] at h; omega
    | true =>
      rw [read] at h
      cases e : read w <;> rw [e, bump, List.cons.injEq] at h <;> omega

lemma parse (w : List Bool) (h : Initial w) :
    Valid r (read w) ↔ Capped r w := by
  induction w with
  | nil => simp [read, Valid, Capped]
  | cons b w ih =>
    rw [Initial] at h
    specialize ih h.1
    rw [Capped, ← ih]
    cases b with
    | false =>
      have ne : w ≠ [] := fun z => by simpa using h.2 z
      simp [run, read, Valid, ne, Nat.one_le_iff_ne_zero]
    | true =>
      rw [read, run]
      cases e : read w with
      | nil =>
        have := (read_nil w).mp e
        subst w
        simp [bump, Valid, run]
        omega
      | cons a t =>
        have eq := head_count h.1 e
        rw [bump, Valid, Valid]
        have hp := head_pos e
        by_cases ht : Valid r t <;> by_cases ne : t = [] <;> simp [ne, ht, Valid] at eq ⊢ <;> omega

theorem write_read (w : List Bool) (h : Initial w) : write (read w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Initial] at h
    specialize ih h.1
    cases b with
    | false =>
      have ne : w ≠ [] := fun z => by simpa using h.2 z
      simp [read, write, ih, ne]
    | true =>
      rw [read]
      cases e : read w with
      | nil =>
        have := (read_nil w).mp e
        subst w
        rfl
      | cons a t =>
        have pos := head_pos e
        rw [e, write] at ih
        rw [bump, write, Nat.add_sub_cancel, show a = (a-1)+1 by omega,
          List.replicate_succ, List.cons_append, ih]

theorem read_sum (w : List Bool) : (read w).sum = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [read, ih, add_comm]
    · rw [read, List.length_cons, ← ih]
      cases read w <;> simp [bump, add_assoc, add_comm, add_left_comm]

end Atoms

end SpringerCuts

end
end CommutingLifts
