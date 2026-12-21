import CircleLists.Ordered.BoxesAction

/-! The Hilbert-space small-operator implication from local output controls and the original real-part bound. -/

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {P s a t} {G : J → H →L[ℂ] H} {R U C : ℝ}
variable (h : Actions P s a t G R U C)
variable {T : V →L[ℂ] H} {r B : ℝ}
variable (ht : ∀ x, ‖adjoint T x‖^2 ≤ B*‖x‖^2 + r * ∑ j ∈ t, (⟪G j x,x⟫_ℂ).re)
include h ht

omit [∀ i, CompleteSpace (K i)] in
theorem Actions.majorant (hb : 0 ≤ B) (hr : 0 ≤ r) :
    majorizes P s T (B+r*(C*(R/2+U*R))) := by
  intro x
  apply (ht x).trans
  rw [add_mul,mul_assoc r]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_nn P s x)) hb)
    (mul_le_mul_of_nonneg_left (h.control x) hr)

theorem Actions.small (hb : 0 ≤ B) (hr : 0 ≤ r) :
    ‖(solve P s).comp T‖^2 ≤ B+r*(C*(R/2+U*R)) := by
  have hR := h.r_nn
  have hU := h.u_nn
  have hC := h.c_nn
  exact Hilbert.small (h.majorant ht hb hr) (by positivity)

end Hilbert

end CircleLists.Ordered
