module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interpolation of products of p−1 affine factors

Taking the negative sum over the prime field extracts the coefficient of
degree p−1. The product formula directly accommodates the shifts in
the two falling factorials of a binomial carry.
-/

namespace OrderedPhases.Defect

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma sum_affine_product {I : Type*} (s : Finset I) (hs : s.card = p-1)
    (u v : I → ZMod p) :
    (∑ a : ZMod p, ∏ i ∈ s, (a * v i + u i)) = -∏ i ∈ s, v i := by
  classical
  simp_rw [prod_add (fun i => _ * v i) u s]
  rw [sum_comm, sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))]
  · have hp : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp only [sdiff_self, prod_mul_distrib, prod_const, hs,
      ← sum_mul, FiniteField.sum_pow_of_ne_zero (ZMod p) _ hp, ZMod.card]
    simp
  · intro t ht hne
    have hl : t.card < Fintype.card (ZMod p)-1 := by
      rw [ZMod.card, ← hs]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hne⟩)
    simp only [prod_mul_distrib, prod_const, ← sum_mul,
      FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ hl, zero_mul]

/-- A falling factorial with step size a. -/
def falling (n : ℕ) (a y : ZMod p) : ZMod p :=
  ∏ i ∈ range n, (y - a * i)

lemma sum_falling_product (m n : ℕ) (hmn : m+n = p-1) (u y v z : ZMod p) :
    (∑ a : ZMod p, falling m a (u + a*y) * falling n a (v + a*z)) =
      -(falling m 1 y * falling n 1 z) := by
  let U : ℕ ⊕ ℕ → ZMod p := Sum.elim (fun _ => u) (fun _ => v)
  let V : ℕ ⊕ ℕ → ZMod p := Sum.elim (fun i => y - i) (fun i => z - i)
  have h := sum_affine_product ((range m).disjSum (range n))
    (by rw [card_disjSum, card_range, card_range, hmn]) U V
  have e (a b c : ZMod p) (i : ℕ) :
      b + a*c - a*i = a*(c-i) + b := by ring
  simpa only [prod_disjSum, U, V, Sum.elim_inl, Sum.elim_inr, falling, one_mul, e] using h

/-- Polarized factor remaining after taking out the first digit. -/
def kernel (a y z : ZMod p) : ZMod p :=
  ∑ k ∈ range (p-1), (falling k a (y-a) / ((k+1).factorial : ℕ)) *
    (falling (p-1-k) a z / ((p-1-k).factorial : ℕ))

lemma sum_kernel (u y v z : ZMod p) :
    (∑ a : ZMod p, kernel a (u+a*y) (v+a*z)) = -kernel 1 y z := by
  unfold kernel
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k+(p-1-k) = p-1 := by rw [mem_range] at hk; omega
  have e (a : ZMod p) : u+a*y-a = u+a*(y-1) := by ring
  simp only [e, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← sum_mul,
    sum_falling_product k (p-1-k) hk', neg_mul]

end OrderedPhases.Defect
