import CircleLists.Ordered.FiniteSpan

/-! The two Hilbert–Schmidt ideal inequalities and a trace budget for an arbitrary collection of rows. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {U V X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem HS.post {T : U →L[ℂ] V} {A : V →L[ℂ] X} {M C : ℝ}
    (h : HS T M) (hA : ‖A‖ ≤ C) : HS (A.comp T) (C^2 * M) := by
  intro n x hx
  apply le_trans _ (mul_le_mul_of_nonneg_left (h n x hx) (sq_nonneg C))
  rw [Finset.mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [comp_apply,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_of_opNorm_le hA _) _

theorem HS.pre [CompleteSpace U] [CompleteSpace V] [CompleteSpace X]
    {T : U →L[ℂ] V} {A : X →L[ℂ] U} {M C : ℝ}
    (h : HS T M) (hA : ‖A‖ ≤ C) : HS (T.comp A) (C^2 * M) := by
  have ha : ‖adjoint A‖ ≤ C := by rwa [adjoint.norm_map]
  have ht := (h.star_le.post ha).star_le
  rwa [adjoint_comp,adjoint_adjoint,adjoint_adjoint] at ht

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)

def budget (M : ℝ) := ∃ u : I → ℝ, (∀ i ∈ s, HS (P i) (u i)) ∧ ∑ i ∈ s, u i ≤ M

variable {P s}

theorem budget.mass_bound {A : X →L[ℂ] H} [CompleteSpace X] {M C : ℝ} {n : ℕ}
    {v : Fin n → X} (h : budget P s M) (ha : ‖A‖ ≤ C) (hv : Orthonormal ℂ v) :
    ∑ j, mass P s (A (v j)) ≤ C^2 * M := by
  obtain ⟨u,hu,ht⟩ := h
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg C))
  unfold mass
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum (fun i hi => (hu i hi).pre ha n v hv)

end Hilbert

end CircleLists.Ordered
