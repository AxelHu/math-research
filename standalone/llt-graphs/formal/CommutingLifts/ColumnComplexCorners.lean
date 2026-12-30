module
public import CommutingLifts.ColumnComplexEndpoint
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The two small Coxeter calculations on the ordered alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ColumnComplex

open Finset
open scoped Classical

namespace Endpoint

def opposite (u v : List (Term α)) :=
  let p := u ++ v.map (fun t => (!t.1, t.2))
  (pos p false).Perm (pos p true)

theorem opposite_sum {α : Type} {A : Type*} [AddCommGroup A]
    {u v : List (Term α)} (h : opposite u v) (pay : ℕ × α → A) :
    ((pos u false).map pay).sum - ((pos u true).map pay).sum =
    ((pos v false).map pay).sum - ((pos v true).map pay).sum := by
  have neg (w : List (Term α)) (b : Bool) :
      pos (w.map (fun t => (!t.1, t.2))) b = pos w (!b) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [pos] at *
      cases b <;> simp at ih <;> cases e : a.1 <;> simp [e, ih]
  have append (w w' : List (Term α)) (b : Bool) :
      pos (w++w') b = pos w b ++ pos w' b := by simp [pos]
  have a := (List.Perm.map pay h).sum_eq
  simp only [append, neg, Bool.not_true, Bool.not_false, List.map_append, List.sum_append] at a
  rw [sub_eq_sub_iff_add_eq_add]
  exact a.trans (add_comm _ _)

def braidTest (w : Word) :=
  opposite (applySteps [0,1,0] [(false,0,w)]) (applySteps [1,0,1] [(false,0,w)])

instance (w : Word) : Decidable (braidTest w) := by unfold braidTest opposite; infer_instance

def ranks : List Word := [[1,1,1],[1,1,2],[1,2,1],[2,1,1],[1,2,2],[2,1,2],[2,2,1],
                            [1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]

set_option maxHeartbeats 6000000 in
theorem braid : ∀ w ∈ ranks, braidTest w := by decide +kernel

def leftTwo : List Word := [[3,3],[4,3]]
def rightTwo : List Word := [[1,1],[2,1]]
def leftThree : List Word := [[4,4,4],[5,4,4],[5,5,4],[6,5,4]]
def rightThree : List Word := [[1,1,1],[2,1,1],[2,2,1],[3,2,1]]

set_option maxHeartbeats 8000000 in
theorem two : ∀ l ∈ leftTwo, ∀ r ∈ rightTwo, agrees l r := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem three : ∀ l ∈ leftThree, ∀ r ∈ rightThree, agrees l r := by decide +kernel


/-- Equality after arbitrary specialization of the signed coefficient table. -/
theorem specialize {A : Type*} [AddCommGroup A] {l r : Word}
    (h : agrees l r) (pay : ℕ × Key → A) :
    ((pos (result l r) false).map pay).sum - ((pos (result l r) true).map pay).sum =
    ((pos (table l r) false).map pay).sum - ((pos (table l r) true).map pay).sum :=
  opposite_sum (u := result l r) (v := table l r) h pay

end Endpoint

end ColumnComplex

end
end CommutingLifts
