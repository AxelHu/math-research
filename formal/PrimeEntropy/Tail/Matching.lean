import PrimeEntropy.Tail.Basic

/-!
# A cross term for a fixed-point-free involution

Orient every pair by choosing one side S. The cross term is bounded by
the total mass of the two off-diagonal rectangles for this cut. The
resulting quadratic inequality uses just one difference of masses.
-/

noncomputable section
open Finset

namespace PrimeEntropy.Tail

variable {α : Type*} [Fintype α]

/-- Every two-cycle crosses a common cut. -/
theorem exists_cut {σ : α → α} (hσ : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i) :
    ∃ S : Finset α, ∀ i, σ i ∈ S ↔ i ∉ S := by
  let e := Fintype.equivFin α
  refine ⟨univ.filter (fun i => e i < e (σ i)), fun i => ?_⟩
  have hn : e (σ i) ≠ e i := fun h => hfix i (e.injective h)
  simp only [mem_filter, mem_univ, true_and, hσ i, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hn⟩

omit [Fintype α] in
private theorem sum_one_side {T U : α → ℝ} {σ : α → α}
    (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i) (S R : Finset α)
    (h : ∀ i ∈ S, σ i ∈ R) :
    (∑ i ∈ S, T i * U (σ i)) ≤ (∑ i ∈ S, T i) * ∑ j ∈ R, U j := by
  rw [sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hU j) (h i hi)) (hT i)

private theorem rectangle_bound {T U : α → ℝ} {σ : α → α}
    (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i)
    {S : Finset α} (hs : ∀ i, σ i ∈ S ↔ i ∉ S) :
    (∑ i, T i * U (σ i)) ≤
      (∑ i ∈ S, T i) * ((∑ i, U i) - ∑ i ∈ S, U i) +
        ((∑ i, T i) - ∑ i ∈ S, T i) * (∑ i ∈ S, U i) := by
  classical
  have h₁ : ∀ i ∈ S, σ i ∈ Sᶜ :=
    fun i hi => mem_compl.mpr fun h => (hs i).mp h hi
  have h₂ : ∀ i ∈ Sᶜ, σ i ∈ S :=
    fun i hi => (hs i).mpr (mem_compl.mp hi)
  have h := add_le_add (sum_one_side hT hU S Sᶜ h₁) (sum_one_side hT hU Sᶜ S h₂)
  rw [sum_add_sum_compl] at h
  rw [← sum_add_sum_compl S T, ← sum_add_sum_compl S U,
    add_sub_cancel_left, add_sub_cancel_left]
  exact h

private theorem rect_scalar {x y s t c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : c ≤ s * (y - t) + (x - s) * t) :
    (2 * c - x * y) * (x * y) ≤ (y * s - x * t) ^ 2 := by
  calc
    _ ≤ (2 * (s * (y - t) + (x - s) * t) - x * y) * (x * y) :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) _)
        (mul_nonneg hx hy)
    _ = (y * s - x * t) ^ 2 - (y * s + x * t - x * y) ^ 2 := by ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- A one-cut bound, without normalizing either tail. -/
theorem collision_cut {T U : α → ℝ} {σ : α → α}
    (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i)
    (hσ : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i) :
    ∃ S : Finset α,
      (2 * (∑ i, T i * U (σ i)) - (∑ i, T i) * (∑ i, U i)) *
        ((∑ i, T i) * (∑ i, U i)) ≤
        ((∑ i, U i) * (∑ i ∈ S, T i) - (∑ i, T i) * (∑ i ∈ S, U i)) ^ 2 := by
  obtain ⟨S, hs⟩ := exists_cut hσ hfix
  exact ⟨S, rect_scalar (sum_nonneg (fun i _ => hT i)) (sum_nonneg (fun i _ => hU i))
    (rectangle_bound hT hU hs)⟩

end PrimeEntropy.Tail
