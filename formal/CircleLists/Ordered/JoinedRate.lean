import CircleLists.Ordered.ChangeRate

/-! One synthesis on the old and new subfamilies suffices for the two correction terms. -/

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
variable (e : Finset I) [DecidableEq I]

def rateData (x : H) (i : I) :=
  if i ∈ s then -M i (P i (delta P s e x)) else M i (P i (solve P (s ∪ e) x))

variable {s e} (h : Disjoint s e)
include h

theorem rate_rhs (x : H) :
    system P (s ∪ e) (correctionRate P s M e x) =
      ∑ i ∈ s ∪ e, adjoint (P i) (rateData P s M e x i) := by
  rw [correctionRate,mul_apply,system_solve,sub_apply,mul_apply,mul_apply,
    twist_apply,twist_apply,sum_union h,sub_eq_neg_add,←Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    rw [rateData,if_pos hi,map_neg]
  · apply sum_congr rfl
    intro i hi
    rw [rateData,if_neg (disjoint_right.mp h hi)]

theorem joined_bound {C : ℝ} (hb : ∀ i ∈ s ∪ e, ‖M i‖ ≤ C) (x : H) :
    cost P (s ∪ e) (correctionRate P s M e x) ≤ C^2 * mass P e (solve P s x) := by
  have hh := (solve_from P (s ∪ e) (Subset.refl (s ∪ e))
    (rateData P s M e x) _ (rate_rhs P M h x)).1
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (old_new_budget P h x) (sq_nonneg C))
  rw [sum_union h,mul_add,mass,mass,Finset.mul_sum,Finset.mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    rw [rateData,if_pos hi,norm_neg,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((M i).le_of_opNorm_le
      (hb i (mem_union_left _ hi)) _) _
  · apply sum_le_sum
    intro i hi
    rw [rateData,if_neg (disjoint_right.mp h hi),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((M i).le_of_opNorm_le
      (hb i (mem_union_right _ hi)) _) _

end Hilbert

end CircleLists.Ordered
