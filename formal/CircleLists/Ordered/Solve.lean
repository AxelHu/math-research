import CircleLists.Ordered.HilbertSystem

/-! The genuine inverse, its positive contraction estimate and the one-quarter block bound. -/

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

theorem left : solve P s * system P s = 1 :=
  Ring.inverse_mul_cancel _ (invertible P s)

theorem right : system P s * solve P s = 1 :=
  Ring.mul_inverse_cancel _ (invertible P s)

theorem solve_system (x : H) : solve P s (system P s x) = x :=
  DFunLike.congr_fun (left P s) x

theorem system_solve (x : H) : system P s (solve P s x) = x :=
  DFunLike.congr_fun (right P s) x

theorem solve_pair (x y : H) : ⟪solve P s x,y⟫_ℂ = ⟪x,solve P s y⟫_ℂ := by
  have h := symmetric P s (solve P s x) (solve P s y)
  rw [system_solve,system_solve] at h
  exact h.symm

theorem solve_energy (x : H) :
    (⟪x,solve P s x⟫_ℂ).re = ‖solve P s x‖^2 + mass P s (solve P s x) := by
  simpa only [system_solve] using system_form P s (solve P s x)

theorem solve_le (x : H) :
    ‖solve P s x‖^2 + mass P s (solve P s x) ≤ ‖x‖ * ‖solve P s x‖ := by
  rw [←solve_energy]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem solve_contraction (x : H) : ‖solve P s x‖ ≤ ‖x‖ := by
  have h := solve_le P s x
  nlinarith only [h,mass_nn P s (solve P s x),sq_nonneg (‖x‖-‖solve P s x‖),
    norm_nonneg x,norm_nonneg (solve P s x)]

theorem solve_norm : ‖solve P s‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun x => by simpa using solve_contraction P s x)

theorem solve_mass (x : H) : mass P s (solve P s x) ≤ (‖x‖/2)^2 := by
  nlinarith only [solve_le P s x,sq_nonneg (‖x‖/2-‖solve P s x‖)]

end Hilbert

end CircleLists.Ordered
