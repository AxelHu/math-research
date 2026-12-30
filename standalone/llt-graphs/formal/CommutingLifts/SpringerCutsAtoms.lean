module
public import CommutingLifts.SpringerCutsPacking
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A reversible split of each nonresonant part into bounded lengths
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Atoms
variable {r m k : ℕ} {t : List ℕ}

/-- Store the lengths from the last block to the first. -/
def Valid (r : ℕ) : List ℕ → Prop
  | [] => True
  | a :: l => 0 < a ∧ a ≤ r ∧ (a = r → l ≠ []) ∧ Valid r l

def Parts (r : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a % r ≠ 0

def expand (r : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => List.replicate (a / r) r ++ a % r :: expand r l

def bump (r : ℕ) : List ℕ → List ℕ
  | [] => [r]
  | x :: l => (x + r) :: l

def pack (r : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => if a = r then bump r (pack r l) else a :: pack r l

@[simp] lemma pack_empty (l : List ℕ) : pack r l = [] ↔ l = [] := by
  cases l with
  | nil => simp [pack]
  | cons a l =>
    simp only [pack, List.cons_ne_nil, iff_false]
    split
    · cases pack r l <;> simp [bump]
    · simp

lemma bounded (h : 0 < r) (hm : m % r ≠ 0) (ht : Valid r t) (k : ℕ) :
    Valid r (List.replicate k r ++ m % r :: t) := by
  induction k with
  | zero =>
    have e := Nat.mod_lt m h
    simpa [Valid, ne_of_lt e] using
      (show 0 < m % r ∧ m % r ≤ r ∧ Valid r t from ⟨by omega, e.le, ht⟩)
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Valid]
    exact ⟨h, le_rfl, by simp, ih⟩

theorem valid_expand (hr : 0 < r) (h : Parts r t) : Valid r (expand r t) := by
  induction t with
  | nil => trivial
  | cons a t ih =>
    rw [expand]
    exact bounded hr (h a (by simp)) (ih fun b e => h b (by simp [e])) _

lemma pack_run (h : 0 < r) (m k : ℕ) (t : List ℕ) :
    pack r (List.replicate k r ++ m % r :: t) = (m % r + k*r) :: pack r t := by
  induction k with
  | zero => simp [pack, ne_of_lt (Nat.mod_lt m h)]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, pack, ite_eq_left rfl, ih, bump]
    simp [Nat.succ_mul, add_assoc]

theorem pack_expand (hr : 0 < r) (t : List ℕ) : pack r (expand r t) = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [expand, pack_run hr, ih, Nat.mul_comm (a/r) r, Nat.mod_add_div]

theorem parts_pack (hv : Valid r t) : Parts r (pack r t) := by
  induction t with
  | nil => simp [Parts, pack]
  | cons a t ih =>
    rw [Valid] at hv
    obtain ⟨ha, har, htail, ht⟩ := hv
    specialize ih ht
    rw [pack]
    by_cases h : a = r
    · rw [ite_eq_left h]
      have ne := (pack_empty (r := r) t).not.mpr (htail h)
      cases e : pack r t with
      | nil => exact (ne e).elim
      | cons b l =>
        rw [e] at ih
        simpa [Parts, bump] using ih
    · rw [ite_eq_right h]
      simpa [Parts, Nat.mod_eq_of_lt (show a < r by omega), ha.ne'] using ih

theorem expand_pack (hv : Valid r t) : expand r (pack r t) = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [Valid] at hv
    obtain ⟨ha, har, htail, ht⟩ := hv
    specialize ih ht
    rw [pack]
    by_cases h : a = r
    · rw [ite_eq_left h]
      have ne := (pack_empty (r := r) t).not.mpr (htail h)
      cases e : pack r t with
      | nil => exact (ne e).elim
      | cons b l =>
        rw [e, expand] at ih
        subst a
        rw [bump, expand, Nat.add_div_right _ ha, Nat.add_mod_right, List.replicate_succ,
          List.cons_append, ih]
    · rw [ite_eq_right h, expand, ih, Nat.div_eq_of_lt (show a < r by omega),
        Nat.mod_eq_of_lt (show a < r by omega)]
      rfl

theorem sum_pack (t : List ℕ) : (pack r t).sum = t.sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [pack, List.sum_cons]
    split
    · rename_i h
      rw [← ih, h]
      cases pack r t <;> simp [bump, add_assoc, add_comm]
    · simp [ih]

end Atoms

end SpringerCuts

end
end CommutingLifts
