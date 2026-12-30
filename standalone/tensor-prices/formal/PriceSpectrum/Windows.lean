module

public import PriceSpectrum.Stairs
public import Mathlib.Algebra.Group.Fin.Basic

/-! The extremal starting point for all prefix sums. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

def rotate (M : Fin a → ℕ) (i : Fin a) (j : Fin a) := M (i+j)

@[simp] theorem rotate_size (M : Fin a → ℕ) (i : Fin a) :
    size (rotate M i) = size M :=
  Equiv.sum_comp (Equiv.addLeft i) M

@[simp] theorem rotate_zero (M : Fin a → ℕ) : rotate M 0 = M := by
  ext
  simp [rotate]

theorem rotate_pref (M : Fin a → ℕ) (i : Fin a) (t : ℕ) :
    pref M (i.val+t) = pref M i.val + pref (rotate M i) t := by
  rw [pref_add]
  simp
  rfl

theorem even_bound (i : Fin a) (t : ℕ) :
    pref (rotate (evenMarks a d) i) t ≤ rise a d t := by
  have h := rise_subadd (a:=a) (d:=d) i.val t
  rw [← pref_even,rotate_pref,pref_even] at h
  exact Nat.le_of_add_le_add_left h

def drift (M : Fin a → ℕ) (t : ℕ) : ℤ := pref M t * (a : ℤ) - (t : ℤ) * size M

theorem drift_period (M : Fin a → ℕ) (t : ℕ) : drift M (a+t) = drift M t := by
  unfold drift
  rw [pref_period]
  push_cast
  ring

theorem drift_residue (M : Fin a → ℕ) (t : ℕ) :
    drift M t = drift M (t % a) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < a
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [drift_period,Nat.add_mod_left,ih b (by have := NeZero.pos a; omega)]

theorem cyclic_min (M : Fin a → ℕ) :
    ∃ i : Fin a, ∀ t : ℕ, rise a (size M) t ≤ pref (rotate M i) t := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (fun j : Fin a => drift M j.val) univ_nonempty
  refine ⟨i,fun t => rise_le.mpr ?_⟩
  have h' := h (↑(i.val+t)) (mem_univ _)
  change drift M i.val ≤ drift M (↑(i.val+t) : Fin a).val at h'
  rw [Fin.val_natCast,← drift_residue,drift,drift,rotate_pref] at h'
  push_cast at h'
  have w : (t : ℤ)*size M ≤ (pref (rotate M i) t : ℤ)*a := by linarith
  exact_mod_cast w

end PhasePrices.Spectrum
