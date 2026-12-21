import CircleLists.Ordered.DiffRows

/-! Uniform block speed without a direct estimate on the unsmoothed factor P. -/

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

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem mass_cost (x : H) : mass P s x ≤ cost P s x :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem sandwich_block {i : I} (hi : i ∈ s) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j ∈ s, ‖M j‖ ≤ C) :
    ‖(sandwich P M s).comp (adjoint (P i))‖ ≤ C/2 := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  let x := solve P s (adjoint (P i) v)
  have h := (twist_bound P M (Subset.refl s) hb x).2
  have hh := (mass_cost P s x).trans (block_adjoint P s hi v).1
  have ht := h.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg C))
  change ‖solve P s (twist P s M x)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [ht]

theorem symm_bound {C : ℝ} {i : I} (hm : ‖M i‖ ≤ C) : ‖symmFactor M i‖ ≤ 2*C := by
  apply (norm_add_le (adjoint (M i)) (M i)).trans
  rw [adjoint.norm_map,two_mul]
  exact add_le_add hm hm

def blockRate (i : I) :=
  (-sandwich P (symmFactor M) s).comp (adjoint (P i)) +
    (solve P s).comp (adjoint ((M i).comp (P i)))

theorem blockRate_bound {i : I} (hi : i ∈ s) {C : ℝ}
    (hm : ∀ j ∈ s, ‖M j‖ ≤ C) : ‖blockRate P s M i‖ ≤ 3*C/2 := by
  have hc := (norm_nonneg _).trans (hm i hi)
  have hs := sandwich_block P s (symmFactor M) hi
    (show 0 ≤ 2*C by positivity) (fun j hj => symm_bound M (hm j hj))
  have hp : ‖(solve P s).comp (adjoint ((M i).comp (P i)))‖ ≤ (1/2)*C := by
    rw [adjoint_comp,←comp_assoc]
    apply (opNorm_comp_le _ _).trans
    rw [adjoint.norm_map]
    exact mul_le_mul (block_norm P s hi) (hm i hi) (norm_nonneg _) (by positivity)
  unfold blockRate
  apply (norm_add_le _ _).trans
  rw [neg_comp,norm_neg]
  linarith only [hs,hp]

end Hilbert

end CircleLists.Ordered
