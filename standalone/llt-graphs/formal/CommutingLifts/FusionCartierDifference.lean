module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Abel

/-!
# Degree bounds in sums of directions by iterated finite differences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

open scoped fwdDiff

variable {M K : Type*} [AddCommMonoid M] [AddCommGroup K]

theorem delta_commute (x y : M) :
    Function.Commute (fwdDiff x : (M → K) → M → K) (fwdDiff y) := by
  intro f
  funext t
  simp only [fwdDiff, add_right_comm t x y]
  abel

theorem delta_zero (x : M) (n : ℕ) :
    (fwdDiff x)^[n] (0 : M → K) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    simp [fwdDiff]

theorem delta_split (x y : M) (f : M → K) :
    fwdDiff (x+y) f = (fun t => fwdDiff x f (t+y)) + fwdDiff y f := by
  funext t
  simp only [Pi.add_apply, fwdDiff, add_assoc, add_comm y x]
  abel

theorem delta_add {x y : M} {f : M → K} {r s : ℕ}
    (hx : (fwdDiff x)^[r+1] f = 0) (hy : (fwdDiff y)^[s+1] f = 0) :
    (fwdDiff (x+y))^[r+s+1] f = 0 := by
  suffices h : ∀ (n r s : ℕ) (g : M → K), r+s = n →
      (fwdDiff x)^[r+1] g = 0 → (fwdDiff y)^[s+1] g = 0 →
      (fwdDiff (x+y))^[n+1] g = 0 from h _ r s f rfl hx hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b g hab ha hb
    have h1 : (fwdDiff (x+y))^[n] (fwdDiff x g) = 0 := by
      cases a with
      | zero =>
        rw [show fwdDiff x g = 0 by simpa using ha]
        exact delta_zero _ _
      | succ a =>
        have hba : (fwdDiff y)^[b+1] (fwdDiff x g) = 0 := by
          rw [(delta_commute y x).iterate_left (b+1) g, hb]
          funext t
          simp [fwdDiff]
        have haa : (fwdDiff x)^[a+1] (fwdDiff x g) = 0 := by
          simpa only [Function.iterate_succ_apply (fwdDiff x) (a+1)] using ha
        rw [show n = a+b+1 by omega]
        exact ih (a+b) (by omega) a b _ rfl haa hba
    have h2 : (fwdDiff (x+y))^[n] (fwdDiff y g) = 0 := by
      cases b with
      | zero =>
        rw [show fwdDiff y g = 0 by simpa using hb]
        exact delta_zero _ _
      | succ b =>
        have hab' : (fwdDiff x)^[a+1] (fwdDiff y g) = 0 := by
          rw [(delta_commute x y).iterate_left (a+1) g, ha]
          funext t
          simp [fwdDiff]
        have hbb : (fwdDiff y)^[b+1] (fwdDiff y g) = 0 := by
          simpa only [Function.iterate_succ_apply (fwdDiff y) (b+1)] using hb
        rw [show n = a+b+1 by omega]
        exact ih (a+b) (by omega) a b _ rfl hab' hbb
    rw [Function.iterate_succ_apply, delta_split, fwdDiff_iter_add, h2, add_zero]
    funext t
    rw [fwdDiff_iter_comp_add, h1]
    rfl

end FusionCartier

end
end CommutingLifts
