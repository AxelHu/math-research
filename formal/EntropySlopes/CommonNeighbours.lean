import EntropySlopes.Packing

/-!
# Weighted common neighbours

A relation of large weighted density has a large subset of left
vertices connected in four steps. The argument works for a subprobability.
-/

open Finset

noncomputable section

namespace EntropySlopes
namespace Graph

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {p : α → ℝ} {N : α → Finset α} {η τ : ℝ}

/-- The set of possible left vertices for a right vertex. -/
def incoming (U : Finset α) (N : α → Finset α) (y : α) :=
  U.filter fun x => y ∈ N x

/-- Total weight of ordered pairs with small common-neighbour mass. -/
def badMass (p : α → ℝ) (N : α → Finset α) (τ : ℝ) (B : Finset α) :=
  ∑ x ∈ B, p x * mass p (B.filter fun z => mass p (N x ∩ N z) < τ)

theorem transpose (hN : ∀ x ∈ U, N x ⊆ U) :
    ∑ y ∈ U, p y * mass p (incoming U N y) =
    ∑ x ∈ U, p x * mass p (N x) := by
  simp only [incoming, mass, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ y ∈ U with y ∈ N x, p x * p y := by
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      split <;> simp [mul_comm]
    _ = _ := by
      have ht : (U.filter fun y => y ∈ N x) = N x := by
        ext y
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => hN x hx h
      rw [ht]

private theorem bad_average_eq (hN : ∀ x ∈ U, N x ⊆ U) :
    ∑ y ∈ U, p y * badMass p N τ (incoming U N y) =
    ∑ x ∈ U, ∑ z ∈ U,
      if mass p (N x ∩ N z) < τ then p x * p z * mass p (N x ∩ N z) else 0 := by
  have hexp (y : α) : p y * badMass p N τ (incoming U N y) =
      ∑ x ∈ U, ∑ z ∈ U,
        if y ∈ N x ∩ N z ∧ mass p (N x ∩ N z) < τ then p x * p z * p y else 0 := by
    simp only [badMass, mass, incoming, sum_filter]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : y ∈ N x
    · simp only [hx, if_true, mul_sum, mem_inter, true_and]
      apply sum_congr rfl
      intro z _
      by_cases hz : y ∈ N z <;> simp [hz]
      split <;> ring
    · simp [hx]
  simp_rw [hexp]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : mass p (N x ∩ N z) < τ
  · simp only [h, if_true, and_true]
    rw [← sum_filter]
    have ht : (U.filter fun y => y ∈ N x ∩ N z) = N x ∩ N z := by
      ext y
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hN x hx (mem_inter.mp h).1
    rw [ht, mass, mul_sum]
  · simp [h]

theorem bad_average (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hN : ∀ x ∈ U, N x ⊆ U) (hτ : 0 ≤ τ) :
    ∑ y ∈ U, p y * badMass p N τ (incoming U N y) ≤ τ := by
  rw [bad_average_eq hN]
  calc
    _ ≤ ∑ x ∈ U, ∑ z ∈ U, p x * p z * τ := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro z _
      split
      · exact mul_le_mul_of_nonneg_left (le_of_lt ‹_›) (mul_nonneg (hp _) (hp _))
      · exact mul_nonneg (mul_nonneg (hp _) (hp _)) hτ
    _ = mass p U * mass p U * τ := by
      simp only [mass, ← sum_mul, ← mul_sum]
    _ ≤ τ := mul_le_of_le_one_left hτ
      (mul_le_one₀ hU (mass_nonneg hp U) hU)

theorem typical_column (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hN : ∀ x ∈ U, N x ⊆ U) (hη : 0 < η)
    (hedge : η ≤ ∑ x ∈ U, p x * mass p (N x)) :
    ∃ B ⊆ U, η / 2 ≤ mass p B ∧
      badMass p N (η^3 / 256) B ≤ (mass p B)^2 / 8 := by
  let τ := η^3 / 256
  let B := incoming U N
  have he : η ≤ ∑ y ∈ U, p y * mass p (B y) := by
    rw [transpose hN]
    exact hedge
  have hb := bad_average hp hU hN (show 0 ≤ τ by unfold τ; positivity)
  have hw : ∃ y ∈ U, η^2 * mass p (B y) > η^3 / 2 + 32 * badMass p N τ (B y) := by
    by_contra! hc
    have hsum' : η^2 * (∑ y ∈ U, p y * mass p (B y)) ≤
        mass p U * (η^3/2) + 32 * (∑ y ∈ U, p y * badMass p N τ (B y)) := by
      rw [mul_sum, mass, sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro y hy
      linarith only [mul_le_mul_of_nonneg_left (hc y hy) (hp y)]
    have h1 := mul_le_mul_of_nonneg_right hU (by positivity : (0:ℝ) ≤ η^3/2)
    have h2 := mul_le_mul_of_nonneg_left he (sq_nonneg η)
    change (∑ y ∈ U, p y * badMass p N τ (B y)) ≤ η^3/256 at hb
    linarith only [hsum',h1,h2,hb,show 0 < η^3 by positivity]
  obtain ⟨y,_,hy⟩ := hw
  have hB : B y ⊆ U := filter_subset _ _
  have h0 : 0 ≤ badMass p N τ (B y) :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (mass_nonneg hp _)
  have h₁ : η / 2 ≤ mass p (B y) := by
    apply le_of_mul_le_mul_left _ (show 0 < η^2 by positivity)
    linarith
  have h₂ := (mass_mono hp hB).trans hU
  refine ⟨B y, hB, h₁, ?_⟩
  change badMass p N τ (B y) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg η),
    pow_le_pow_left₀ (by positivity) h₁ 2,show 0 < η^3 by positivity]

end Graph
end EntropySlopes
