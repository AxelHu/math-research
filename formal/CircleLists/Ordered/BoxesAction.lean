import CircleLists.Ordered.Overlap

/-! Local tests for non-self-adjoint output kernels, allowing a separate localized input error. -/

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
variable {J : Type*} [DecidableEq J] (a : I → J) (t : Finset J)

structure Actions (G : J → H →L[ℂ] H) (R U C : ℝ) where
  output : J → H →L[ℂ] H
  input : J → H →L[ℂ] H
  assigned : ∀ i ∈ s, a i ∈ t
  outer : ∀ x, ∑ j ∈ t, ‖output j x‖^2 ≤ (R*‖x‖)^2
  inner : ∀ x, ∑ j ∈ t, ‖input j x‖^2 ≤ (U*‖x‖)^2
  supported : ∀ j ∈ t, ∀ x, ⟪G j x,x⟫_ℂ = ⟪G j x,output j x⟫_ℂ
  domination : ∀ j ∈ t, ∀ x, ‖G j x‖ ≤ C * (grouped P s a x j + ‖input j x‖)
  r_nn : 0 ≤ R
  u_nn : 0 ≤ U
  c_nn : 0 ≤ C

variable {P s a t} {G : J → H →L[ℂ] H} {R U C : ℝ}
variable (h : Actions P s a t G R U C)
include h

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem Actions.control (x : H) :
    ∑ j ∈ t, (⟪G j x,x⟫_ℂ).re ≤ C * (R/2 + U*R) * cost P s x := by
  let q (j : J) := ‖h.output j x‖
  let p (j : J) := ‖h.input j x‖
  have he (j : J) (hj : j ∈ t) :
      (⟪G j x,x⟫_ℂ).re ≤ C * (grouped P s a x j * q j + p j * q j) := by
    rw [h.supported j hj,←add_mul,←mul_assoc]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.domination j hj x) (norm_nonneg _)))
  apply (sum_le_sum he).trans
  rw [←Finset.mul_sum,sum_add_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.c_nn
  rw [add_mul]
  apply add_le_add (group_pair P s a t h.assigned x q h.r_nn (h.outer x))
  have hu := h.u_nn
  have hr := h.r_nn
  have hx : ‖x‖^2 ≤ cost P s x := le_add_of_nonneg_right (mass_nn _ _ _)
  apply (pair_sum t p q (by exact mul_nonneg hu (norm_nonneg _))
    (by exact mul_nonneg hr (norm_nonneg _)) (h.inner x) (h.outer x)).trans
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hu hr)]

end Hilbert

end CircleLists.Ordered
