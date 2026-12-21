import TrialitySlices.Weights

/-!
# Archimedean height bounds

In the vector representation the two expanding/contracting weights are
squares. In each half-spin representation all weights have modulus equal
to the square root of the dominant vector modulus or its reciprocal.
-/

namespace TrialitySlices

open Finset

noncomputable def vectorChar (z : Cartan) : ℂ :=
  ∑ i, (z i ^ 2 + (z i)⁻¹ ^ 2)

structure HyperbolicCartan (z : Cartan) : Prop where
  expanding : 1 < ‖z 0‖
  compact : ∀ i, i ≠ 0 → ‖z i‖ = 1

namespace HyperbolicCartan

variable {z : Cartan} (L : HyperbolicCartan z)

include L

theorem norm_lower (i : Fin 4) : 1 ≤ ‖z i‖ := by
  by_cases hi : i = 0
  · rw [hi]
    exact L.expanding.le
  · exact (L.compact i hi).ge

theorem norm_upper (i : Fin 4) : ‖z i‖ ≤ ‖z 0‖ := by
  by_cases hi : i = 0
  · exact le_of_eq (by rw [hi])
  · rw [L.compact i hi]
    exact L.expanding.le

theorem vector_bound : ‖vectorChar z‖ ≤ 8 * ‖z 0‖ ^ 2 := by
  have hsq : 1 ≤ ‖z 0‖ ^ 2 := one_le_pow₀ L.expanding.le
  unfold vectorChar
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, 2 * ‖z 0‖ ^ 2 := by
      refine sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow, norm_inv, two_mul]
      refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (L.norm_upper i) _) ?_
      exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (L.norm_lower i))).trans hsq
    _ = _ := by simp; ring

theorem weight_bound (s : Finset (Fin 4)) : ‖spinWeight z s‖ ≤ ‖z 0‖ ^ 2 := by
  rw [norm_spinWeight z L.compact]
  split
  · exact (inv_le_one_of_one_le₀ L.expanding.le).trans (one_le_pow₀ L.expanding.le)
  · rw [sq]
    exact le_mul_of_one_le_left (norm_nonneg _) L.expanding.le

theorem pos_bound : ‖posChar z‖ ≤ 16 * ‖z 0‖ ^ 2 := by
  unfold posChar
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset (Fin 4)).powerset, ‖z 0‖ ^ 2 := by
      refine sum_le_sum fun s _ ↦ ?_
      split
      · exact L.weight_bound s
      · rw [norm_zero]
        exact sq_nonneg _
    _ = _ := by simp

theorem neg_bound : ‖negChar z‖ ≤ 16 * ‖z 0‖ ^ 2 := by
  unfold negChar
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset (Fin 4)).powerset, ‖z 0‖ ^ 2 := by
      refine sum_le_sum fun s _ ↦ ?_
      split
      · rw [norm_zero]
        exact sq_nonneg _
      · exact L.weight_bound s
    _ = _ := by simp

end HyperbolicCartan

end TrialitySlices
