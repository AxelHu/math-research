import FourierEnvelopes.Factorization

/-!
# Exact inclusion-exclusion over minimal zero sums
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem no_minimal_iff {y : J → ℤ} (hy : ∀ i, y i ≠ 0) :
    (∀ e, ¬MinimalZero y e) ↔ Reduced y := by
  constructor
  · intro hn t ht i hi
    let H := t.powerset.filter fun e => e.Nonempty ∧ ∑ j ∈ e, y j = 0
    have h : t ∈ H := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ⟨i, hi⟩, ht⟩
    obtain ⟨e, he, hmin⟩ := H.exists_min_image card ⟨_, h⟩
    obtain ⟨hes, hne, hz⟩ := mem_filter.mp he
    refine (hn e ⟨hne, hz, ?_⟩).elim
    intro u hu hnu hzu
    have huH : u ∈ H :=
      mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans (mem_powerset.mp hes)), hnu, hzu⟩
    exact (not_lt_of_ge (hmin _ huH)) (card_lt_card hu)
  · intro hr e he
    obtain ⟨i, hi⟩ := he.1
    exact hy i (hr e he.2.1 i hi)

def test (y : J → ℤ) (e : Finset J) : ℂ := if MinimalZero y e then 1 else 0

omit [DecidableEq J] in
theorem event_product {y : J → ℤ} (hy : ∀ i, y i ≠ 0) :
    ∏ e, (1 - test y e) = if Reduced y then (1:ℂ) else 0 := by
  by_cases h : Reduced y
  · rw [if_pos h]
    exact prod_eq_one fun e _ => by simp [test, (no_minimal_iff hy).mpr h e]
  · rw [if_neg h]
    rw [← no_minimal_iff hy] at h
    push Not at h
    obtain ⟨e, he⟩ := h
    exact prod_eq_zero (mem_univ e) (by simp [test, he])

omit [Fintype J] [DecidableEq J] in
theorem hit_product (k : A → ℤ) (E : Finset (Finset J)) (x : J → A) :
    ∏ e ∈ E, test (k ∘ x) e = if Satisfies k E x then (1:ℂ) else 0 := by
  by_cases h : Satisfies k E x
  · rw [if_pos h]
    exact prod_eq_one fun e he => if_pos (h e he)
  · rw [if_neg h]
    unfold Satisfies at h
    push Not at h
    obtain ⟨e, he, hh⟩ := h
    exact prod_eq_zero he (if_neg hh)

variable [Fintype A]

def lifted (k : A → ℤ) (v : J → A → ℂ) : ℂ :=
  ∑ x with Reduced (k ∘ x), ∏ i, v i (x i)

theorem inclusion {k : A → ℤ} (hn : ∀ a, k a ≠ 0) (v : J → A → ℂ) :
    lifted k v = ∑ E : Finset (Finset J), (-1 : ℂ)^E.card * intersection k v E := by
  have he (x : J → A) :
      (if Reduced (k ∘ x) then ∏ i, v i (x i) else 0) =
      ∑ E : Finset (Finset J), (-1 : ℂ)^E.card *
        if Satisfies k E x then ∏ i, v i (x i) else 0 := by
    calc
      _ = (∏ e, (1 - test (k ∘ x) e)) * ∏ i, v i (x i) := by
        rw [event_product (y := k ∘ x) (fun i => hn (x i))]
        split <;> simp
      _ = _ := by
        rw [prod_sub (fun _ => (1:ℂ)) (test (k ∘ x)), powerset_univ, sum_mul]
        refine sum_congr rfl fun E _ => ?_
        rw [prod_const_one, mul_one, hit_product, mul_assoc]
        split <;> simp
  unfold lifted
  rw [sum_filter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [intersection, sum_filter, mul_sum]

end
end FourierEnvelopes
