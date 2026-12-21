import CircleLists.Ordered.PinComparison
import Mathlib.Analysis.InnerProductSpace.Positive

/-! A finite family with different, possibly infinite-dimensional, output Hilbert spaces. -/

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

def mass (x : H) := ∑ i ∈ s, ‖P i x‖^2

def block := ∑ i ∈ s, (adjoint (P i)).comp (P i)

def system := 1 + block P s

def solve := Ring.inverse (system P s)

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem mass_nn (x : H) : 0 ≤ mass P s x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem block_form (x y : H) :
    ⟪block P s x,y⟫_ℂ = ∑ i ∈ s, ⟪P i x,P i y⟫_ℂ := by
  simp only [block,ContinuousLinearMap.sum_apply,comp_apply,sum_inner,adjoint_inner_left]

theorem re_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x

theorem system_form (x : H) :
    (⟪system P s x,x⟫_ℂ).re = ‖x‖^2 + mass P s x := by
  rw [system,add_apply,one_apply,inner_add_left,block_form,Complex.add_re,Complex.re_sum]
  simp only [mass,re_diag]

theorem symmetric (x y : H) : ⟪system P s x,y⟫_ℂ = ⟪x,system P s y⟫_ℂ := by
  simp only [system,add_apply,one_apply,inner_add_left,inner_add_right,block_form]
  simp only [block,ContinuousLinearMap.sum_apply,comp_apply,inner_sum,adjoint_inner_right]

theorem invertible : IsUnit (system P s) := by
  apply isUnit_of_forall_le_norm_inner_map _ (c:=1) (by simp)
  intro x
  apply le_trans _ (Complex.re_le_norm _)
  rw [system_form]
  simpa using mass_nn P s x

end Hilbert

end CircleLists.Ordered
