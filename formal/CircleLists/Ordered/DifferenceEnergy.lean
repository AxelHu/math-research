import CircleLists.Ordered.Difference

/-! Positive differences and pointwise cutoff error on Hilbert vectors; no square roots of operators are needed. -/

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

def cost (x : H) := ‖x‖^2 + mass P s x

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem cost_nn (x : H) : 0 ≤ cost P s x :=
  add_nonneg (sq_nonneg _) (mass_nn _ _ _)

theorem block_real (x : H) : (⟪block P s x,x⟫_ℂ).re = mass P s x := by
  rw [block_form,Complex.re_sum]
  simp only [re_diag,mass]

variable (e : Finset I) [DecidableEq I]

theorem delta_pair (x y : H) :
    ⟪delta P s e x,y⟫_ℂ = ⟪x,delta P s e y⟫_ℂ := by
  rw [delta,sub_apply,sub_apply,inner_sub_left,inner_sub_right,solve_pair,solve_pair]

variable {s e} (h : Disjoint s e)
include h

theorem old_cost (x : H) :
    cost P s (delta P s e x) =
      (⟪delta P s e x,x⟫_ℂ).re - mass P e (solve P (s ∪ e) x) := by
  have hu := congrArg (fun T : H →L[ℂ] H => (⟪T x,x⟫_ℂ).re) (old_energy P h)
  simp only [mul_apply,sub_apply,inner_sub_left,Complex.sub_re] at hu
  rw [delta_pair,system_form,solve_pair,block_real] at hu
  exact hu

theorem new_cost (x : H) :
    cost P (s ∪ e) (delta P s e x) =
      mass P e (solve P s x) - (⟪delta P s e x,x⟫_ℂ).re := by
  have hu := congrArg (fun T : H →L[ℂ] H => (⟪T x,x⟫_ℂ).re) (new_energy P h)
  simp only [mul_apply,sub_apply,inner_sub_left,Complex.sub_re] at hu
  rw [delta_pair,system_form,solve_pair,block_real] at hu
  exact hu

theorem delta_pos (x : H) : 0 ≤ (⟪delta P s e x,x⟫_ℂ).re := by
  have ht := cost_nn P s (delta P s e x)
  rw [old_cost P h] at ht
  exact (mass_nn P e _).trans (sub_nonneg.mp ht)

theorem delta_bound (x : H) :
    cost P (s ∪ e) (delta P s e x) ≤ mass P e (solve P s x) := by
  rw [new_cost P h]
  exact sub_le_self _ (delta_pos P h x)

end Hilbert

end CircleLists.Ordered
