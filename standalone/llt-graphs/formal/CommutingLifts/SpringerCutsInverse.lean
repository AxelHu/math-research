module
public import CommutingLifts.SpringerCutsStrings

/-!
# The composition bijection on each fixed length
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Atoms
variable {r n : ℕ} {t : List ℕ}

lemma initial_prefix (k : ℕ) (w : List Bool) (h : Initial w) :
    Initial (List.replicate k true ++ w) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [List.replicate_succ, Initial] using ih

@[simp] lemma write_nil (t : List ℕ) : write t = [] ↔ t = [] := by
  cases t <;> simp [write]

theorem initial_write (t : List ℕ) : Initial (write t) := by
  induction t with
  | nil => trivial
  | cons a t ih =>
    rw [write]
    apply initial_prefix
    simp [Initial, ih]

lemma read_prefix (k : ℕ) (w : List Bool) {a : ℕ} (h : read w = a :: t) :
    read (List.replicate k true ++ w) = (a+k) :: t := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, read, ih, bump, Nat.add_assoc]

theorem read_write (h : Valid r t) : read (write t) = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [Valid] at h
    specialize ih h.2.2.2
    have one : read (decide (t = []) :: write t) = 1 :: t := by
      by_cases e : t = []
      · subst t
        rfl
      · simp [e, read, ih]
    rw [write, read_prefix _ _ one, Nat.add_sub_cancel' h.1]

theorem write_length (h : Valid r t) : (write t).length = t.sum := by
  rw [← read_sum, read_write h]

lemma sum_expand (hr : 0 < r) (t : List ℕ) : (expand r t).sum = t.sum := by
  rw [← sum_pack (r := r), pack_expand hr]

/-- The empty composition and the empty word correspond. Positive lengths
encode precisely the initial-one strings with a bound on all runs. -/
def stringsEquiv (hr : 0 < r) (n : ℕ) :
    {w : List Bool // Initial w ∧ Capped r w ∧ w.length = n} ≃
    {t : List ℕ // Parts r t ∧ t.sum = n} where
  toFun w := ⟨pack r (read w.val), parts_pack ((parse _ w.property.1).mpr w.property.2.1),
    by rw [sum_pack, read_sum, w.property.2.2]⟩
  invFun t := by
    have h := valid_expand hr t.property.1
    refine ⟨write (expand r t.val), initial_write _, ?_, ?_⟩
    · rw [← parse _ (initial_write _), read_write h]
      exact h
    · rw [write_length h, sum_expand hr, t.property.2]
  left_inv w := by
    apply Subtype.ext
    change write (expand r (pack r (read w.val))) = w.val
    rw [expand_pack ((parse _ w.property.1).mpr w.property.2.1), write_read _ w.property.1]
  right_inv t := by
    apply Subtype.ext
    change pack r (read (write (expand r t.val))) = t.val
    rw [read_write (valid_expand hr t.property.1), pack_expand hr]

end Atoms

end SpringerCuts

end
end CommutingLifts
