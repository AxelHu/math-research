import CircleLists.Ordered.BlockSpeed

/-! An inverse block and the actual derivative of a difference, with self-adjointness proved by uniqueness. -/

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

theorem derivative_block {i : I} (hi : i ∈ s)
    (h : ∀ j ∈ s, HasDerivAt (fun r => P r j) ((M j).comp (P t j)) t) :
    HasDerivAt (fun r => (solve (P r) s).comp (adjoint (P r i))) (blockRate (P t) s M i) t :=
  comp_diff (solve_rows P s M h) (adjoint_diff (h i hi))

theorem derivative_bounds {i : I} (hi : i ∈ s) {C : ℝ} (hm : ∀ j ∈ s, ‖M j‖ ≤ C)
    (h : ∀ j ∈ s, HasDerivAt (fun r => P r j) ((M j).comp (P t j)) t) :
    ‖deriv (fun r => solve (P r) s) t‖ ≤ C/2 ∧
    ‖deriv (fun r => (solve (P r) s).comp (adjoint (P r i))) t‖ ≤ 3*C/2 := by
  rw [(solve_rows P s M h).deriv,(derivative_block P s M hi h).deriv,norm_neg]
  have hc := (norm_nonneg _).trans (hm i hi)
  have hs := sandwich_bound (P t) (symmFactor M)
    (show 0 ≤ 2*C by positivity) (fun j hj => symm_bound M (hm j hj))
  exact ⟨by linarith only [hs],blockRate_bound _ _ _ hi hm⟩

variable {e : Finset I} [DecidableEq I]

theorem delta_adjoint (Q : (i : I) → H →L[ℂ] K i) :
    adjoint (delta Q s e) = delta Q s e := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,delta_pair]

theorem adjoint_delta_diff
    (h : ∀ i ∈ s ∪ e, HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t) :
    adjoint (changeRate (P t) s (symmFactor M) e) = changeRate (P t) s (symmFactor M) e := by
  have hd := delta_rows P s M h
  have ha := adjoint_diff hd
  simp_rw [delta_adjoint] at ha
  exact ha.unique hd

end Hilbert

end CircleLists.Ordered
