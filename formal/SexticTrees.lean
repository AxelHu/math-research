import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
The two-point score obstruction for a special-fiber tree. This file
starts from the pole, ramification and local angular inequalities.
The geometric proof of those inputs and the degree search are separate.
-/

namespace SexticTrees

open Finset

def score (p e : ℤ) : ℤ := if e < p then 2 else if e = p then 1 else 0

theorem score_bounds (p e : ℤ) : 0 ≤ score p e ∧ score p e ≤ 2 := by
  unfold score
  split_ifs <;> omega

theorem score_zero {p e : ℤ} (h : p < e) : score p e = 0 := by
  unfold score
  split_ifs <;> omega

theorem score_two {p e : ℤ} (h : e < p) : score p e = 2 := by
  simp [score, h]

theorem lower {p e : ℤ} (h : p ≤ e) : p - (e-1) ≤ score p e := by
  unfold score
  split_ifs <;> omega

theorem upper {p e : ℤ} (h : e ≤ p) : score p e ≤ 1 + (p-e) := by
  unfold score
  split_ifs <;> omega

variable {I : Type*} (s : Finset I) (p e : I → ℤ)

/-- No strict surplus means the score dominates the demand remaining
after the full Riemann-Hurwitz allowance. -/
theorem active (r : ℤ) (hd : 2*r ≤ ∑ i ∈ s, p i)
    (hr : ∑ i ∈ s, (e i-1) ≤ 2*r-2) :
    2 ≤ ∑ i ∈ s, score (p i) (e i) := by
  classical
  by_cases h : ∀ i ∈ s, p i ≤ e i
  · have hu : (∑ i ∈ s, (p i - (e i-1))) ≤ ∑ i ∈ s, score (p i) (e i) :=
      sum_le_sum fun i hi ↦ lower (h i hi)
    rw [sum_sub_distrib] at hu
    linarith
  · obtain ⟨i, hf⟩ := not_forall.mp h
    obtain ⟨hi, hh⟩ := Classical.not_imp.mp hf
    have hu : score (p i) (e i) ≤ ∑ j ∈ s, score (p j) (e j) :=
      single_le_sum (f := fun j ↦ score (p j) (e j)) (fun j _ ↦ (score_bounds _ _).1) hi
    rwa [score_two (lt_of_not_ge hh)] at hu

/-- The cluster inequality only has to hold when all spokes have p ≥ e.
Otherwise one edge already has zero score. -/
theorem cluster
    (ha : (∀ i ∈ s, e i ≤ p i) → (∑ i ∈ s, (p i - e i)) ≤ (s.card : ℤ)-2) :
    (∑ i ∈ s, score (p i) (e i)) ≤ 2*(s.card : ℤ)-2 := by
  classical
  by_cases h : ∀ i ∈ s, e i ≤ p i
  · have hu : (∑ i ∈ s, score (p i) (e i)) ≤ ∑ i ∈ s, (1+(p i-e i)) :=
      sum_le_sum fun i hi ↦ upper (h i hi)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hu
    linarith [ha h]
  · obtain ⟨i, hf⟩ := not_forall.mp h
    obtain ⟨hi, hh⟩ := Classical.not_imp.mp hf
    have hu : (∑ j ∈ s.erase i, score (p j) (e j)) ≤ ∑ _j ∈ s.erase i, (2:ℤ) :=
      sum_le_sum fun j _ ↦ (score_bounds _ _).2
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Int.natCast_sub (card_pos.mpr ⟨i, hi⟩),
      Int.natCast_one] at hu
    rw [← add_sum_erase _ _ hi, score_zero (lt_of_not_ge hh)]
    linarith

/-- The small-characteristic obstruction can arise only in the angular
test. Strictly positive, strictly sub-characteristic orders are units. -/
theorem unit_order {p e q b : ℤ} (hp : 0 < p) (he : 0 < e)
    (hb : p+e ≤ b) (hq : b < q) : ¬ q ∣ p+e := by
  intro h
  have h' := Int.le_of_dvd (by omega : 0 < p+e) h
  omega

/-- Two distinct image lines: add the two capacity inequalities. -/
theorem two_images (hk : 2 ≤ s.card) (hc : (∑ i ∈ s, p i) ≤ ∑ i ∈ s, e i) :
    (∑ i ∈ s, (p i-e i)) ≤ (s.card : ℤ)-2 := by
  rw [sum_sub_distrib]
  omega

variable {A T : Type*} [DecidableEq A] [DecidableEq T]

/-- In a bipartite graph meeting the local inequalities, the number
of edges is at least the total number of vertices. The functions
'a' and 't' give the endpoints of each edge. -/
theorem edge_surplus (av : Finset A) (tv : Finset T) (a : I → A) (t : I → T) (r : A → ℤ)
    (ha : ∀ i ∈ s, a i ∈ av) (ht : ∀ i ∈ s, t i ∈ tv)
    (hd : ∀ j ∈ av, 2*r j ≤ ∑ i ∈ s with a i = j, p i)
    (hr : ∀ j ∈ av, (∑ i ∈ s with a i = j, (e i-1)) ≤ 2*r j-2)
    (hc : ∀ j ∈ tv, (∀ i ∈ s.filter (fun x ↦ t x = j), e i ≤ p i) →
      (∑ i ∈ s with t i = j, (p i-e i)) ≤ ((s.filter fun i ↦ t i = j).card : ℤ)-2) :
    av.card + tv.card ≤ s.card := by
  have lo : (∑ _j ∈ av, (2:ℤ)) ≤ ∑ j ∈ av, ∑ i ∈ s with a i = j, score (p i) (e i) :=
    sum_le_sum fun j hj ↦ active _ p e (r j) (hd j hj) (hr j hj)
  have hi : (∑ j ∈ tv, ∑ i ∈ s with t i = j, score (p i) (e i)) ≤
      ∑ j ∈ tv, (2*((s.filter fun i ↦ t i = j).card : ℤ)-2) :=
    sum_le_sum fun j hj ↦ cluster _ p e (hc j hj)
  have tot := sum_fiberwise_of_maps_to ht (fun _ ↦ (1:ℤ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at tot
  rw [sum_fiberwise_of_maps_to ha, sum_const, nsmul_eq_mul] at lo
  rw [sum_fiberwise_of_maps_to ht, sum_sub_distrib, ← mul_sum, tot, sum_const, nsmul_eq_mul] at hi
  omega

end SexticTrees
