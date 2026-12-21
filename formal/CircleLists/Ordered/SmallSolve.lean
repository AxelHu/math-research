import CircleLists.Ordered.TraceTransfer

/-! Compress the output operator using the Hilbert system and its quadratic majorant. -/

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem solve_adjoint : adjoint (solve P s) = solve P s := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,solve_pair]

theorem solve_cost (x : H) : cost P s (solve P s x) ≤ ‖x‖^2 := by
  rw [sq]
  exact (solve_le P s x).trans
    (mul_le_mul_of_nonneg_left (solve_contraction P s x) (norm_nonneg _))

variable {P s} {T : V →L[ℂ] H} {L : ℝ}

theorem small (ht : majorizes P s T L) (hl : 0 ≤ L) :
    ‖(solve P s).comp T‖^2 ≤ L := by
  apply (Real.le_sqrt (norm_nonneg _) hl).mp
  rw [←adjoint.norm_map ((solve P s).comp T),adjoint_comp,solve_adjoint]
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [comp_apply,mul_pow,Real.sq_sqrt hl]
  exact (ht _).trans (mul_le_mul_of_nonneg_left (solve_cost P s x) hl)

omit [∀ i, CompleteSpace (K i)] in
theorem majorizes.transport {Q : (i : I) → H →L[ℂ] K i} {C : ℝ}
    (h : majorizes Q s T L) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (hh : ∀ i ∈ s, ∀ z, ‖Q i z‖^2 ≤ C * ‖P i z‖^2) :
    majorizes P s T (L*C) := by
  intro x
  apply (h x).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [cost,cost,mul_add,mass,mass,Finset.mul_sum]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hc) (sum_le_sum (fun i hi => hh i hi x))

end Hilbert

end CircleLists.Ordered
