import CircleLists.Ordered.JoinedRate

/-! Sharp allocation of the two squared terms for a direct trace estimate. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)
variable (M : (i : I) → K i →L[ℂ] K i)

theorem sub_bound {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u - v‖^2 ≤ 5/4 * ‖u‖^2 + 5 * ‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-4*‖v‖)]

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem cost_sub (u v : H) :
    cost P s (u - v) ≤ 5/4 * cost P s u + 5 * cost P s v := by
  have hm : mass P s (u - v) ≤ 5/4 * mass P s u + 5 * mass P s v := by
    unfold mass
    rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [map_sub]
    exact sub_bound _ _
  unfold cost
  linarith only [hm,sub_bound u v]

variable {s} {e : Finset I} [DecidableEq I]

theorem rate_energy (h : Disjoint s e) {C : ℝ} (hb : ∀ i ∈ s ∪ e, ‖M i‖ ≤ C) (x : H) :
    cost P (s ∪ e) (changeRate P s M e x) ≤
      5/4 * (C^2 * mass P e (solve P s x)) + 5 * mass P e (sandwich P M s x) := by
  rw [split_vector P M h]
  apply (cost_sub _ _ _ _).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (joined_bound P M h hb x) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (delta_bound P h _) (by norm_num)

end Hilbert

end CircleLists.Ordered
