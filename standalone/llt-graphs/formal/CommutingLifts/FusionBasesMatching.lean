module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic

/-!
# Maximum endpoint matchings by a scan of the two adjacent blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open scoped Classical

namespace Matching

/-- A plus contributes an available first endpoint. A minus either uses
one earlier endpoint or stays unmatched. A column is read minus first. -/
inductive Feasible : ℕ → List Bool → ℕ → Prop where
  | done (a : ℕ) : Feasible a [] 0
  | plus {a t w} : Feasible (a+1) w t → Feasible a (true :: w) t
  | skip {a t w} : Feasible a w t → Feasible a (false :: w) t
  | take {a t w} : Feasible a w t → Feasible (a+1) (false :: w) (t+1)

def scan : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: w, a => scan w (a+1)
  | false :: w, 0 => scan w 0
  | false :: w, a+1 => scan w a + 1

theorem lipschitz (w : List Bool) (a : ℕ) :
    scan w (a+1) ≤ scan w a + 1 := by
  induction w generalizing a with
  | nil => simp [scan]
  | cons x w ih =>
    cases x with
    | false =>
      cases a with
      | zero => simp [scan]
      | succ b =>
        simp only [scan]
        exact Nat.succ_le_succ (ih b)
    | true => exact ih (a+1)

theorem attainable (w : List Bool) (a : ℕ) : Feasible a w (scan w a) := by
  induction w generalizing a with
  | nil => exact .done _
  | cons x w ih =>
    cases x with
    | false =>
      cases a with
      | zero => exact .skip (ih 0)
      | succ b => exact .take (ih b)
    | true => exact .plus (ih _)

theorem optimal {a t : ℕ} {w : List Bool} (h : Feasible a w t) : t ≤ scan w a := by
  induction h with
  | done => exact Nat.zero_le _
  | plus _ ih => exact ih
  | @skip a t w _ ih =>
    cases a with
    | zero => exact ih
    | succ b => exact Nat.le_trans ih (lipschitz w b)
  | take _ ih => exact Nat.succ_le_succ ih

theorem pluses (n a : ℕ) (w : List Bool) :
    scan (List.replicate n true ++ w) a = scan w (a+n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, ih, show a+1+n = a+(n+1) by omega]

theorem minuses (n a : ℕ) (w : List Bool) :
    scan (List.replicate n false ++ w) a = scan w (a-n) + min a n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases a with
    | zero => simp [scan, ih]
    | succ a =>
      rw [scan, ih, Nat.succ_sub_succ_eq_sub,
        show min (a+1) (n+1) = min a n + 1 by omega, Nat.add_assoc]

theorem column (a h j : ℕ) (w : List Bool) :
    scan (List.replicate j false ++ (List.replicate (h-j) true ++ w)) a =
      scan w (a-j+(h-j)) + min a j := by
  rw [minuses, pluses]

end Matching

end FusionBases

end
end CommutingLifts
