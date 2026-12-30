module

public import FourAnalysis.Covering

@[expose] public section

/-!
# Popular differences and bad pairs in a common neighbourhood

A direct dependent-random-choice argument for the polynomial BSG input.
Both path-counting steps are expressed as lower bounds on the same
difference representation count.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace Popular

open scoped Classical Pointwise
variable {Y : Type*} [AddCommGroup Y] [Fintype Y]

def pop (A : Finset Y) (t : ℝ) := univ.filter (fun d => t ≤ (reps A d : ℝ))

lemma mem_pop (A : Finset Y) (t : ℝ) (d : Y) :
    d ∈ pop A t ↔ t ≤ reps A d := by
  simp only [pop, mem_filter, mem_univ, true_and]

lemma reps_sum (A : Finset Y) : (∑ d, (reps A d : ℝ)) = (A.card : ℝ) ^ 2 := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, sq] using
    (sum_difference A (fun _ => 1)).symm

omit [Fintype Y] in
lemma reps_le (A : Finset Y) (d : Y) : (reps A d : ℝ) ≤ A.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

lemma pop_size (A : Finset Y) (t : ℝ) :
    t * (pop A t).card ≤ (A.card : ℝ) ^ 2 := by
  rw [mul_comm, ← nsmul_eq_mul, ← reps_sum]
  exact (card_nsmul_le_sum (pop A t) (fun d => (reps A d : ℝ)) t
    (fun d h => (mem_pop _ _ _).mp h)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _))

def nbr (A D : Finset Y) (y : Y) := A.filter (fun x => x-y ∈ D)

def missing (S E : Finset Y) (x : Y) := S.filter (fun z => x-z ∉ E)

def holes (S E : Finset Y) : ℝ := ∑ x ∈ S, ((missing S E x).card : ℝ)

lemma energy_split (A : Finset Y) (t : ℝ) (ht : 0 ≤ t) :
    energy A ≤ t * (A.card : ℝ) ^ 2 +
      A.card * ∑ y ∈ A, ((nbr A (pop A t) y).card : ℝ) := by
  have hc (D : Finset Y) : (∑ y ∈ A, ((nbr A D y).card : ℝ)) =
      ∑ d, (reps A d : ℝ) * (if d ∈ D then 1 else 0) := by
    rw [← sum_difference, sum_comm]
    simp only [sum_boole, nbr]
  rw [hc, ← reps_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun d _ => ?_)
  by_cases hd : d ∈ pop A t
  · rw [ite_eq_left hd, mul_one, sq]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right (reps_le A d) (by positivity))
  · rw [ite_eq_right hd, mul_zero, mul_zero, add_zero, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge (mt (mem_pop _ _ _).mpr hd))
      (Nat.cast_nonneg _)

omit [Fintype Y] in
/-- Common neighbours give distinct representations as differences in D. -/
lemma common_reps (A D : Finset Y) (x z : Y) :
    (A.filter (fun y => x-y ∈ D ∧ z-y ∈ D)).card ≤ reps D (x-z) := by
  refine card_le_card_of_injOn (fun y => z-y) ?_ ?_
  · intro y hy
    obtain ⟨_, hx, hz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hz, by rwa [sub_add_sub_cancel]⟩
  · intro u _ v _ he
    exact sub_right_injective he

omit [Fintype Y] in
lemma holes_split (A D E : Finset Y) :
    (∑ y ∈ A, holes (nbr A D y) E) =
      ∑ x ∈ A, ∑ z ∈ A, if x-z ∉ E then
        ((A.filter (fun y => x-y ∈ D ∧ z-y ∈ D)).card : ℝ) else 0 := by
  have he (y : Y) : holes (nbr A D y) E = ∑ x ∈ A, ∑ z ∈ A,
      if x-z ∉ E then (if x-y ∈ D ∧ z-y ∈ D then (1 : ℝ) else 0) else 0 := by
    unfold holes missing nbr
    rw [sum_filter]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hx : x-y ∈ D
    · rw [ite_eq_left hx, filter_filter]
      simp only [hx, true_and, ← sum_boole]
      refine sum_congr rfl (fun z _ => ?_)
      split_ifs <;> simp_all
    · simp [hx]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  by_cases h : x-z ∈ E <;> simp [h, sum_boole]

lemma holes_total (A D : Finset Y) (t : ℝ) (ht : 0 ≤ t) :
    (∑ y ∈ A, holes (nbr A D y) (pop D t)) ≤ (A.card : ℝ) ^ 2 * t := by
  rw [holes_split, sq, mul_assoc]
  have he : (A.card : ℝ) * (A.card * t) = ∑ _ ∈ A, ∑ _ ∈ A, t := by
    simp only [sum_const, nsmul_eq_mul]
  rw [he]
  refine sum_le_sum (fun x _ => sum_le_sum (fun z _ => ?_))
  split
  · rename_i h
    exact (Nat.cast_le.mpr (common_reps A D x z)).trans
      (le_of_not_ge (mt (mem_pop _ _ _).mpr h))
  · exact ht

end Popular

end
end FourAnalysis.Inversion
