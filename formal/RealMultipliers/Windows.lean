import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Count

/-! Windows are indexed by their starting positions, including overlaps.
The continuation parameter makes concatenation and cyclic counts uniform. -/
namespace RealMultipliers.Blocks

variable {α : Type*} {u v x y : List α} {j k : ℕ}

/-- Each start in the first word contributes its next j letters, truncated only
when the second word does not supply enough letters. -/
def starts (j : ℕ) : List α → List α → List (List α)
  | [], _ => []
  | a :: w, z => ((a :: w) ++ z).take j :: starts j w z

def copies (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => w ++ copies w n

def ordinary (j : ℕ) (w : List α) : List (List α) :=
  (starts j w []).filter (fun b => b.length == j)

def cyclic (j : ℕ) (w : List α) : List (List α) := starts j w (copies w j)

@[simp] theorem starts_length (j : ℕ) (w z : List α) : (starts j w z).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [starts, ih]

theorem starts_at (j : ℕ) (w z : List α) (i : ℕ) (hi : i < w.length) :
    (starts j w z)[i]'(by simpa using hi) = (w.drop i ++ z).take j := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem starts_append (j : ℕ) (u v z : List α) :
    starts j (u ++ v) z = starts j u (v ++ z) ++ starts j v z := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, starts, ih, List.append_assoc]

theorem copies_add (w : List α) (m n : ℕ) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add, copies, copies, ih, List.append_assoc]

theorem copies_succ (w : List α) (n : ℕ) : copies w (n+1) = copies w n ++ w := by
  simpa [copies] using copies_add w n 1

@[simp] theorem copies_length (w : List α) (n : ℕ) : (copies w n).length = w.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem shorter (h : u.take k = v.take k) (hj : j ≤ k) : u.take j = v.take j := by
  simpa only [List.take_take, Nat.min_eq_left hj] using congrArg (List.take j) h

theorem prefix_append (h : u.take k = v.take k) (hl : u.length = v.length)
    (e : x.take k = y.take k) : (u ++ x).take k = (v ++ y).take k := by
  rw [List.take_append, List.take_append, h, hl, shorter e (Nat.sub_le _ _)]

theorem starts_congr (h : x.take j = y.take j) (w : List α) :
    starts j w x = starts j w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [starts, starts, ih]
    exact congrArg (fun b => b :: starts j w y) (prefix_append rfl rfl h)

/-- Includes arbitrary right continuations, in addition to common initial
segments and equal lengths. No decidable equality assumption is needed. -/
structure Matched (k : ℕ) (u v : List α) : Prop where
  length : u.length = v.length
  initial : u.take k = v.take k
  windows : ∀ j ≤ k, ∀ z, List.Perm (starts j u z) (starts j v z)

namespace Matched

theorem refl (k : ℕ) (u : List α) : Matched k u u :=
  ⟨rfl, rfl, fun _ _ _ => List.Perm.refl _⟩

theorem symm (h : Matched k u v) : Matched k v u :=
  ⟨h.length.symm, h.initial.symm, fun j hj z => (h.windows j hj z).symm⟩

theorem trans (h : Matched k u v) (g : Matched k v x) : Matched k u x :=
  ⟨h.length.trans g.length, h.initial.trans g.initial,
    fun j hj z => (h.windows j hj z).trans (g.windows j hj z)⟩

theorem append (h : Matched k u v) (g : Matched k x y) :
    Matched k (u ++ x) (v ++ y) := by
  refine ⟨by simp only [List.length_append, h.length, g.length],
    prefix_append h.initial h.length g.initial, fun j hj z => ?_⟩
  have e : (x ++ z).take j = (y ++ z).take j :=
    prefix_append (shorter g.initial hj) g.length rfl
  rw [starts_append, starts_append, starts_congr e]
  exact (h.windows j hj _).append (g.windows j hj z)

theorem context (h : Matched k u v) (p q : List α) :
    Matched k (p ++ u ++ q) (p ++ v ++ q) :=
  ((refl _ _).append h).append (refl _ _)

theorem repeated (h : Matched k u v) (n : ℕ) : Matched k (copies u n) (copies v n) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih => exact h.append ih

theorem count_windows (h : Matched k u v) (hj : j ≤ k) :
    List.Perm (ordinary j u) (ordinary j v) ∧ List.Perm (cyclic j u) (cyclic j v) := by
  refine ⟨(h.windows j hj []).filter _, ?_⟩
  unfold cyclic
  rw [starts_congr (shorter (h.repeated j).initial hj)]
  exact h.windows j hj _

theorem ordinary_and_cyclic [DecidableEq α] (h : Matched k u v)
    (hj : j ≤ k) (b : List α) :
    (ordinary j u).count b = (ordinary j v).count b ∧
      (cyclic j u).count b = (cyclic j v).count b :=
  ⟨(h.count_windows hj).1.count_eq b, (h.count_windows hj).2.count_eq b⟩

end Matched
end RealMultipliers.Blocks
