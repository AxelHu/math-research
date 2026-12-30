module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Highest products of signed sums of commuting square-zero elements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace TestBox

variable {R ι : Type*} [CommRing R]

theorem square_step {x : R} (hx : x^2 = 0) (y : R) (n : ℕ) :
    (x+y)^(n+1) = y^(n+1) + (n+1 : R)*x*y^n := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, Nat.cast_succ]
    calc
      _ = y^(n+1+1) + ((n : R)+1+1)*x*y^(n+1) + (n+1 : R)*x^2*y^n := by ring
      _ = _ := by rw [hx]; ring

variable {x : ι → R} (h : ∀ i, (x i)^2 = 0)

include h in
theorem kills (s : Finset ι) {i : ι} (hi : i ∈ s) :
    x i * ∏ j ∈ s, x j = 0 := by
  obtain ⟨w, hw⟩ := dvd_prod_of_mem x hi
  rw [hw, ← mul_assoc, ← pow_two, h, zero_mul]

include h in
theorem highest (s : Finset ι) :
    (∑ i ∈ s, x i)^s.card = (s.card.factorial : R) * ∏ i ∈ s, x i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have zero : (∑ j ∈ s, x j)^(s.card+1) = 0 := by
      rw [pow_succ', ih, mul_left_comm, sum_mul]
      rw [sum_eq_zero (fun j hj => kills h s hj), mul_zero]
    rw [card_insert_of_notMem hi, sum_insert hi, prod_insert hi,
      square_step (h i), zero, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

include h in
theorem vanishes (s : Finset ι) :
    (∑ i ∈ s, x i)^(s.card+1) = 0 := by
  rw [pow_succ', highest h s, mul_left_comm, sum_mul]
  rw [sum_eq_zero (fun j hj => kills h s hj), mul_zero]

/-- One terminal chooses a subset of the independent increments. -/
def height (x : ι → R) (s : Finset ι) := ∑ j ∈ s, x j

def separating (s t : Finset ι) := (s \ t) ∪ (t \ s)

def signed (x : ι → R) (s : Finset ι) (i : ι) := if i ∈ s then x i else -x i

theorem signed_sum (x : ι → R) (s t : Finset ι) :
    height x s - height x t = ∑ j ∈ separating s t, signed x s j := by
  have d1 := sum_sdiff (f := x) (inter_subset_left (s₁ := s) (s₂ := t))
  have d2 := sum_sdiff (f := x) (inter_subset_right (s₁ := s) (s₂ := t))
  have ds : Disjoint (s \ t) (t \ s) := by
    rw [disjoint_left]
    intro i h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have a : ∑ j ∈ s \ t, signed x s j = ∑ j ∈ s \ t, x j := by
    apply sum_congr rfl
    intro j hj
    exact ite_eq_left (mem_sdiff.mp hj).1
  have b : ∑ j ∈ t \ s, signed x s j = ∑ j ∈ t \ s, -x j := by
    apply sum_congr rfl
    intro j hj
    exact ite_eq_right (mem_sdiff.mp hj).2
  have e1 : s \ (s ∩ t) = s \ t := by ext; simp
  have e2 : t \ (s ∩ t) = t \ s := by ext; simp
  rw [e1] at d1
  rw [e2] at d2
  unfold height separating
  rw [sum_union ds, a, b, sum_neg_distrib, ← d1, ← d2]
  ring

include h in
theorem signed_square (s : Finset ι) (i : ι) : (signed x s i)^2 = 0 := by
  unfold signed
  split <;> simp [h i]

end TestBox

end FusionBases

end
end CommutingLifts
