module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Suspensions on consecutive terms of a multivariable p-typical ray
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A basis element uses the relation cell in the coordinates of I.
The first term is the number of remaining bottom cells. -/
def degree (q m : J → ℕ) (I : Finset J) : ℕ :=
  Fintype.card J - I.card +
    2 * ∑ j, (m j - 1 + if j ∈ I then 1 else 0) / q j

/-- Changing the pivot does not require matching the two subsets. -/
theorem compare (q : J → ℕ) {m w : J → ℕ} (hm : ∀ j, 0 < m j)
    (step : ∀ j, m j < w j)
    {I K : Finset J} (h : I.card ≤ K.card) : degree q m K ≤ degree q w I := by
  apply Nat.add_le_add (Nat.sub_le_sub_left h _)
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro j _
  apply Nat.div_le_div_right
  have hj := hm j
  have h' := step j
  split_ifs <;> omega

def weight (p : ℕ) (z : J → ℕ) (s : ℕ) (j : J) := p ^ s * z j

theorem transition {p : ℕ} (hp : 1 < p) {z : J → ℕ} (hz : ∀ j, 0 < z j)
    (q : J → ℕ) (s : ℕ) {I K : Finset J} (h : I.card ≤ K.card) :
    degree q (weight p z s) K ≤ degree q (weight p z (s + 1)) I := by
  refine compare q ?_ ?_ h
  · exact fun j => Nat.mul_pos (Nat.pow_pos (by omega)) (hz j)
  · intro j
    apply Nat.mul_lt_mul_of_pos_right _ (hz j)
    rw [pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left hp (Nat.pow_pos (n := s) (by omega : 0 < p))

theorem degree_parity (q m : J → ℕ) (I : Finset J) :
    degree q m I % 2 = (Fintype.card J - I.card) % 2 := by
  unfold degree
  omega

end WittLayers

end
end CommutingLifts
