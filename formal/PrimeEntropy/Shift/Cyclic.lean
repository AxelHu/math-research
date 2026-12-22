import PrimeEntropy.Shift.Pinsker
import Mathlib.Data.ZMod.Basic

/-!
# Translating a law with a missing atom

On a cycle the variation between a law and its unit translate dominates
the entire height range. The argument uses a simple path and needs no
primality assumption.
-/

noncomputable section

open Finset Real EntropySubgroups.Section

namespace PrimeEntropy.Shift

variable {α : Type*} [Fintype α] {P : α → ℝ} {θ : ℝ}

theorem isLaw_perm (hP : IsLaw P) (e : Equiv.Perm α) : IsLaw (P ∘ e) :=
  ⟨fun x => hP.1 (e x), (Equiv.sum_comp e P).trans hP.2⟩

theorem H_perm (P : α → ℝ) (e : Equiv.Perm α) : H (P ∘ e) = H P :=
  Equiv.sum_comp e (fun x => P x * (-log (P x)))

/-- Entropy gain for a permutation whose variation dominates the largest atom. -/
theorem perm_gain (hP : IsLaw P) (e : Equiv.Perm α) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hm : ∀ x, P x ≤ tv P (P ∘ e)) :
    H P + 2 * θ * (1 - θ) * exp (-2 * H P) ≤ H (mix θ P (P ∘ e)) :=
  pinsker_exp hP (isLaw_perm hP e) h0 h1 (H_perm P e) hm

variable {n : ℕ} [NeZero n] {T : ZMod n → ℝ}

/-- The law of an integer residue after adding one. -/
def shiftOne (T : ZMod n → ℝ) (x : ZMod n) : ℝ := T (x - 1)

theorem shiftOne_isLaw (hT : IsLaw T) : IsLaw (shiftOne T) :=
  isLaw_perm hT (Equiv.subRight 1)

theorem H_shiftOne (T : ZMod n → ℝ) : H (shiftOne T) = H T :=
  H_perm T (Equiv.subRight 1)

/-- Follow the simple increasing path from `z` to `x`. The positive
increments on this path are bounded by those on the entire cycle. -/
theorem sub_le_tv_shiftOne (hT : IsLaw T) (x z : ZMod n) :
    T x - T z ≤ tv T (shiftOne T) := by
  let k := (x - z).val
  let a : ℕ → ZMod n := fun i => z + (i : ZMod n) + 1
  let f : ZMod n → ℝ := fun y =>
    if shiftOne T y ≤ T y then T y - shiftOne T y else 0
  have hf : ∀ y, 0 ≤ f y := by
    intro y
    unfold f
    split_ifs with h
    · exact sub_nonneg.mpr h
    exact le_rfl
  have ha : Set.InjOn a ↑(range k) := by
    intro i hi j hj he
    have he' : (i : ZMod n) = j := add_left_cancel (add_right_cancel he)
    have hi' : i < n := (mem_range.mp hi).trans (ZMod.val_lt _)
    have hj' : j < n := (mem_range.mp hj).trans (ZMod.val_lt _)
    simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using
      congrArg ZMod.val he'
  have he : (∑ i ∈ range k, (T (z + ((i + 1 : ℕ) : ZMod n)) - T (z + (i : ZMod n)))) =
      T x - T z := by
    simpa only [k, ZMod.natCast_zmod_val, add_sub_cancel, Nat.cast_zero, add_zero] using
      sum_range_sub (fun i => T (z + (i : ZMod n))) k
  rw [tv_eq_sum hT (shiftOne_isLaw hT), ← he]
  calc
    _ ≤ ∑ i ∈ range k, f (a i) := by
      refine sum_le_sum fun i _ => ?_
      simp only [f, a, shiftOne, add_sub_cancel_right, Nat.cast_add_one, ← add_assoc]
      split_ifs with h
      · exact le_rfl
      exact sub_nonpos.mpr (le_of_not_ge h)
    _ = ∑ y ∈ (range k).image a, f y := (sum_image ha).symm
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)

/-- A missing point gives the peak-height bound at every atom. -/
theorem le_tv_shiftOne (hT : IsLaw T) (hz : ∃ z, T z = 0) (x : ZMod n) :
    T x ≤ tv T (shiftOne T) := by
  obtain ⟨z, he⟩ := hz
  simpa only [he, sub_zero] using sub_le_tv_shiftOne hT x z

theorem shiftOne_gain (hT : IsLaw T) (hz : ∃ z, T z = 0)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    H T + 2 * θ * (1 - θ) * exp (-2 * H T) ≤ H (mix θ T (shiftOne T)) :=
  pinsker_exp hT (shiftOne_isLaw hT) h0 h1 (H_shiftOne T) (le_tv_shiftOne hT hz)

end PrimeEntropy.Shift
