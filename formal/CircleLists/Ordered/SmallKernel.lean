import CircleLists.Ordered.Lists

/-! Complete finite implication from nested masks and spatial list tests to the small-operator bound. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped Matrix.Norms.L2Operator

namespace Weights

variable {Z W C Ω I J : Type*} [Fintype Z] [Fintype W] [Fintype Ω] [Fintype I] [Fintype J]
variable [DecidableEq Z] {F : I → Matrix Z Z ℂ} {E : J → Matrix Z Z ℂ} {L H B r : ℝ}

variable (P : Weights Ω) (T : Matrix Z W ℂ) (D : Ω → List (Mask Z W C))
variable (hn : ∀ ω, nested (D ω)) (A : Lists (P.upperKernel T D) F E L H B)

include hn A

theorem local_majorant :
    gram (P.transform T D) ≤ (H+B) • (1 : Matrix Z Z ℂ) + ∑ i, F i :=
  (P.ordered_tt T D hn).trans (A.comparison (P.upperKernel_psd T D hn).isHermitian)

theorem resolvent_majorant (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ H+B) :
    gram (damp r F * P.transform T D) ≤
      (H+B+r*(Real.sqrt L/2)) • damp r F := by
  have hh : ∀ z, (hits A.support z:ℝ) ≤ (Real.sqrt L)^2 := by
    rw [Real.sq_sqrt hL.le]
    exact A.count
  exact small_damp A.self A.supported hh (by positivity) hr hM (P.local_majorant T D hn A)

theorem small [DecidableEq W] (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ H+B) :
    ‖damp r F * P.transform T D‖^2 ≤ H+B+r*(Real.sqrt L/2) :=
  small_operator A.self A.supported A.count hL hr hM (P.local_majorant T D hn A)

end Weights

end CircleLists.Ordered
