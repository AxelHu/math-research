module
public import CommutingLifts.FusionMinorsBalls

/-!
# Moving an advance contraction past an initial list of eliminations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Balls

variable {ι : Type*}

def jump (D : ι → ι → ℤ) (v : ι) (s : ℤ) (i j : ι) : ℤ :=
  shortcut (D i j) (D i v) (D j v) s

/-- Retain the center while reducing its distances. Only entries between
distinct surviving vertices will be read. The chosen value at (w,w)
makes the commutation identity literal on the whole array. -/
def shrink (D : ι → ι → ℤ) (w : ι) (r : ℤ) (i j : ι) : ℤ :=
  if i = w then
    if j = w then D i j - 2*r else D i j - r
  else if j = w then D i j - r else jump D w r i j

theorem symm {D : ι → ι → ℤ} (hD : ∀ i j, D i j = D j i) (v : ι) (s : ℤ) :
    ∀ i j, jump D v s i j = jump D v s j i := by
  intro i j
  unfold jump shortcut
  rw [hD i j, Int.add_comm (D i v)]

theorem commute {D : ι → ι → ℤ} (hD : ∀ i j, D i j = D j i)
    {v w : ι} (hne : v ≠ w) {r s : ℤ} (h : r+s ≤ D w v) :
    jump (shrink D w r) v s = shrink (jump D v s) w r := by
  funext i j
  by_cases hi : i = w
  · subst i
    by_cases hj : j = w
    · subst j
      simp only [jump, shrink, hne, ite_false, ite_true, shortcut]
      omega
    · simp only [jump, shrink, ite_true, hj, hne, ite_false, hD v w]
      rw [show shortcut (D j v) (D j w) (D w v) r =
        shortcut (D j v) (D w v) (D j w) r by unfold shortcut; rw [Int.add_comm]]
      rw [hD j w]
      exact at_center _ _ _ _ _ h
  · by_cases hj : j = w
    · subst j
      simp only [jump, shrink, ite_true, hi, hne, ite_false, hD v w, shortcut]
      omega
    · simp only [jump, shrink, hi, hj, hne, ite_false, hD v w]
      rw [show shortcut (D j v) (D j w) (D w v) r =
        shortcut (D j v) (D w v) (D j w) r by unfold shortcut; rw [Int.add_comm]]
      rw [show shortcut (D j w) (D j v) (D w v) s =
        shortcut (D j w) (D w v) (D j v) s by unfold shortcut; rw [Int.add_comm]]
      exact exchange _ _ _ _ _ _ _ _ h

def run (D : ι → ι → ℤ) : List (ι × ℤ) → ι → ι → ℤ
  | [] => D
  | (v,s) :: rest => run (jump D v s) rest

def Separated (D : ι → ι → ℤ) (w : ι) (r : ℤ) : List (ι × ℤ) → Prop
  | [] => True
  | (v,s) :: rest =>
    v ≠ w ∧ r+s ≤ D w v ∧ Separated (jump D v s) w r rest

theorem run_symm {D : ι → ι → ℤ} (hD : ∀ i j, D i j = D j i)
    (L : List (ι × ℤ)) : ∀ i j, run D L i j = run D L j i := by
  induction L generalizing D with
  | nil => exact hD
  | cons hd L ih =>
    obtain ⟨v,s⟩ := hd
    exact ih (symm hD v s)

theorem move {D : ι → ι → ℤ} (hD : ∀ i j, D i j = D j i)
    {w : ι} {r : ℤ} {L : List (ι × ℤ)} (hs : Separated D w r L) :
    run (shrink D w r) L = shrink (run D L) w r := by
  induction L generalizing D with
  | nil => rfl
  | cons hd L ih =>
    obtain ⟨v,s⟩ := hd
    obtain ⟨hne,h,rest⟩ := hs
    rw [run, commute hD hne h, run]
    exact ih (symm hD v s) rest

end Balls

end FusionMinors

end
end CommutingLifts
