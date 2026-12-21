import CircleLists.Ordered.DiffInverse

/-! Recover both derivatives only from differentiability of the rectangular rows by left multipliers. -/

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
variable (P : ℝ → (i : I) → H →L[ℂ] K i) (s : Finset I)
variable (M : (i : I) → K i →L[ℂ] K i)
variable {t : ℝ}

def symmFactor (i : I) := adjoint (M i) + M i

theorem row_diff (i : I) (h : HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t) :
    HasDerivAt (fun r => (adjoint (P r i)).comp (P r i))
      ((adjoint (P t i)).comp ((symmFactor M i).comp (P t i))) t := by
  have ha := comp_diff (adjoint_diff h) h
  rw [adjoint_comp] at ha
  convert ha using 1
  ext x
  simp only [symmFactor,comp_apply,add_apply,map_add]

theorem system_diff
    (h : ∀ i ∈ s, HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t) :
    HasDerivAt (fun r => system (P r) s) (twist (P t) s (symmFactor M)) t := by
  have hb : HasDerivAt (fun r => block (P r) s) (twist (P t) s (symmFactor M)) t :=
    HasDerivAt.fun_sum (fun i hi => row_diff P M i (h i hi))
  exact hb.const_add _

theorem solve_rows
    (h : ∀ i ∈ s, HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t) :
    HasDerivAt (fun r => solve (P r) s) (-sandwich (P t) (symmFactor M) s) t :=
  solve_diff P s (symmFactor M) (system_diff P s M h)

theorem delta_rows {e : Finset I} [DecidableEq I]
    (h : ∀ i ∈ s ∪ e, HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t) :
    HasDerivAt (fun r => delta (P r) s e) (changeRate (P t) s (symmFactor M) e) t :=
  delta_diff P s (symmFactor M) e
    (system_diff P s M (fun i hi => h i (mem_union_left _ hi))) (system_diff P (s ∪ e) M h)

end Hilbert

end CircleLists.Ordered
