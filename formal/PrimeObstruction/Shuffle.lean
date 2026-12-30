import Mathlib.Data.List.Lex
import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Basic

namespace PrimeObstruction.Series
universe u

variable {α : Type u}

/-- An ordered interleaving of two lists. -/
inductive Shuffle : List α → List α → List α → Prop where
  | nil : Shuffle [] [] []
  | left {u v w : List α} (a : α) : Shuffle u v w → Shuffle (a::u) v (a::w)
  | right {u v w : List α} (a : α) : Shuffle u v w → Shuffle u (a::v) (a::w)

namespace Shuffle

variable {u v w : List α}

theorem symm (h : Shuffle u v w) : Shuffle v u w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

theorem empty (w : List α) : Shuffle w [] w := by
  induction w with
  | nil => exact .nil
  | cons a _ ih => exact .left a ih

theorem length (h : Shuffle u v w) : w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih | right _ _ ih => simp only [List.length_cons, ih]; omega

theorem of_empty (h : Shuffle u [] w) : w = u := by
  induction u generalizing w with
  | nil => cases h; rfl
  | cons a u ih =>
    cases h with
    | left _ h => rw [ih h]

theorem before (l : List α) (h : Shuffle u v w) : Shuffle (l ++ u) v (l ++ w) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact .left a ih

theorem concat (u v : List α) : Shuffle u v (u ++ v) := by
  simpa using before u (empty v).symm

theorem flat {β : Type*} (f : α → List β) (h : Shuffle u v w) :
    Shuffle (u.flatMap f) (v.flatMap f) (w.flatMap f) := by
  induction h with
  | nil => exact .nil
  | left a _ ih =>
    simp only [List.flatMap_cons]
    exact before (f a) ih
  | right a _ ih =>
    simp only [List.flatMap_cons]
    exact (before (f a) ih.symm).symm

end Shuffle

variable [LinearOrder α]

/-- The initial word of a recursively bracketed commutator. -/
inductive Leading : List α → Prop where
  | one (x : α) : Leading [x]
  | bracket {u v : List α} :
      Leading u → Leading v → u ++ v < v ++ u → Leading (u ++ v)

theorem Leading.ne_nil {w : List α} (h : Leading w) : w ≠ [] := by
  induction h with
  | one => simp
  | bracket _ _ _ hu _ => simp [hu]

/-- A shuffle relation in which w is a largest term. -/
def UpperShuffle (w : List α) : Prop :=
  ∃ u v : List α, u ≠ [] ∧ v ≠ [] ∧ Shuffle u v w ∧
    ∀ z, Shuffle u v z → z ≤ w

theorem cons_strict (x : α) {u v : List α} (h : u < v) : x :: u < x :: v :=
  List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩)

theorem prepend_strict (l : List α) {u v : List α} (h : u < v) :
    l ++ u < l ++ v := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact cons_strict a ih

theorem min_first_le (x : α) (u : List α) (hx : ∀ y ∈ u, x ≤ y) :
    x :: u ≤ u ++ [x] := by
  induction u with
  | nil => exact le_rfl
  | cons a l ih =>
    rcases (hx a List.mem_cons_self).eq_or_lt with he | hl
    · subst a
      exact List.cons_le_cons x (ih (fun y hy => hx y (.tail _ hy)))
    · exact (List.cons_lt_cons_iff.mpr (.inl hl)).le

theorem min_last (x : α) {u : List α} (hn : u ≠ []) (hx : ∀ y ∈ u, x ≤ y) :
    UpperShuffle (u ++ [x]) := by
  refine ⟨u, [x], hn, by simp, Shuffle.concat _ _, ?_⟩
  clear hn
  induction u with
  | nil =>
    intro z hz
    rw [hz.symm.of_empty]
    exact le_rfl
  | cons a l ih =>
    intro z hz
    cases hz with
    | left _ h => exact List.cons_le_cons a (ih (fun y hy => hx y (.tail _ hy)) _ h)
    | right _ h =>
      rw [h.of_empty]
      exact min_first_le x _ hx

end PrimeObstruction.Series
