import EntropySlopes.Differences

/-!
# From weighted energy to small difference sets

The normalization by L makes the argument valid even for a measure
much lighter than the original one. No lower bound on individual
positive masses occurs in the conclusion.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sums (U : Finset G) : Finset G :=
  (U ×ˢ U).image fun z => z.1 + z.2

def conv (U : Finset G) (p q : G → ℝ) (t : G) : ℝ :=
  ∑ z ∈ U ×ˢ U with z.1 + z.2 = t, p z.1 * q z.2

def energy (U : Finset G) (p : G → ℝ) : ℝ :=
  ∑ t ∈ sums U, conv U p p t ^ 2

variable {p q : G → ℝ} {U : Finset G} {L η : ℝ}

theorem conv_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (U : Finset G) (t : G) :
    0 ≤ conv U p q t :=
  sum_nonneg fun z _ => mul_nonneg (hp z.1) (hq z.2)

theorem energy_nonneg (U : Finset G) (p : G → ℝ) : 0 ≤ energy U p :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem conv_total (U : Finset G) (p q : G → ℝ) :
    ∑ t ∈ sums U, conv U p q t = mass p U * mass q U := by
  unfold conv sums
  rw [sum_fiberwise_of_maps_to (s := U ×ˢ U) (g := fun z => z.1 + z.2)
    (fun _ hz => mem_image_of_mem _ hz) (fun z => p z.1 * q z.2)]
  rw [sum_product, mass, mass, sum_mul_sum]

theorem conv_bound (hp : ∀ x, 0 ≤ p x) (hqL : ∀ x, q x * L ≤ 1)
    (t : G) : conv U p q t * L ≤ mass p U := by
  rw [conv, sum_filter, sum_product, sum_mul]
  apply sum_le_sum
  intro x _
  rw [sum_mul]
  calc
    _ ≤ ∑ y ∈ U, if y = t - x then p x else 0 := by
      apply sum_le_sum
      intro y _
      change (if x + y = t then p x * q y else 0) * L ≤ _
      by_cases he : x + y = t
      · have hy : y = t - x := eq_sub_iff_add_eq.mpr (by rw [add_comm, he])
        rw [if_pos he, if_pos hy, mul_assoc]
        exact mul_le_of_le_one_right (hp _) (hqL y)
      · rw [if_neg he, zero_mul]
        split
        · exact hp _
        · exact le_rfl
    _ ≤ p x := by
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact hp _

theorem energy_bound (hp : ∀ x, 0 ≤ p x) (hpL : ∀ x, p x * L ≤ 1) :
    energy U p * L ≤ mass p U ^ 3 := by
  rw [energy, sum_mul]
  calc
    _ ≤ ∑ t ∈ sums U, conv U p p t * mass p U := by
      apply sum_le_sum
      intro t _
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (conv_bound hp hpL t) (conv_nonneg hp hp U t)
    _ = _ := by rw [← sum_mul, conv_total]; ring

theorem sums_in (U S : Finset G) (p : G → ℝ) :
    ∑ t ∈ S, conv U p p t = ∑ x ∈ U, p x * mass p (Graph.neighbours U S x) := by
  rw [show (∑ t ∈ S, conv U p p t) =
        ∑ z ∈ U ×ˢ U with z.1 + z.2 ∈ S, p z.1 * p z.2 from
      sum_fiberwise_eq_sum_filter (U ×ˢ U) S (fun z => z.1 + z.2) (fun z => p z.1 * p z.2)]
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  simp [Graph.neighbours, mass, sum_filter, mul_sum, mul_ite]

theorem popular_sums (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hL : 0 < L) (hpL : ∀ x, p x * L ≤ 1)
    (hη : 0 < η) (he : 2*η ≤ energy U p * L) :
    ∃ S : Finset G, S.card * η ≤ L ∧ η ≤ ∑ t ∈ S, conv U p p t := by
  let a := conv U p p
  let S := (sums U).filter fun t => η ≤ a t * L
  have ha (t : G) : 0 ≤ a t := conv_nonneg hp hp U t
  have hsum : ∑ t ∈ sums U, a t ≤ 1 := by
    rw [show a = conv U p p from rfl, conv_total]
    exact mul_le_one₀ hU (mass_nonneg hp U) hU
  refine ⟨S,?_,?_⟩
  · calc
      _ = ∑ _ ∈ S, η := by simp
      _ ≤ ∑ t ∈ S, a t * L := sum_le_sum fun _ ht => (mem_filter.mp ht).2
      _ ≤ L := by
        rw [← sum_mul]
        apply mul_le_of_le_one_left hL.le
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => ha t)).trans hsum
  · have hb : ∑ t ∈ sums U, a t ^ 2 * L ≤
        ∑ t ∈ sums U, ((if η ≤ a t * L then a t else 0) + η * a t) := by
      apply sum_le_sum
      intro t _
      rw [sq, mul_assoc]
      split
      · have h := mul_le_of_le_one_right (ha t) ((conv_bound hp hpL t).trans hU)
        exact h.trans (le_add_of_nonneg_right (mul_nonneg hη.le (ha t)))
      · rw [zero_add, mul_comm η]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge ‹_›) (ha t)
    rw [← sum_mul, sum_add_distrib, ← sum_filter, ← mul_sum] at hb
    change energy U p * L ≤ (∑ t ∈ S, conv U p p t) + η * ∑ t ∈ sums U, a t at hb
    linarith only [hb, he, mul_le_of_le_one_right hη.le hsum]

/-- Explicit weighted graph conclusion used in the uniform extraction. -/
theorem extract_differences (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hL : 0 < L) (hpL : ∀ x, p x * L ≤ 1)
    (hη : 0 < η) (he : 2*η ≤ energy U p * L) :
    ∃ D ⊆ U, η / 4 ≤ mass p D ∧ (differences D).card * η^11 ≤ 2^18 * L := by
  obtain ⟨S,hs,h⟩ := popular_sums hp hU hL hpL hη he
  rw [sums_in] at h
  exact Graph.difference_bound hp hU hL hpL hη hs h

end EntropySlopes
