import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-! A bilinear map on spanning lists. No basis choices in the
varying spaces are needed. -/
noncomputable section
namespace MovingExceptions.Motion
open Set Submodule
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I Z : Type*} {u : I → E} {v : Z → X}

theorem spanning_pairs (T : X →L[ℝ] E →L[ℝ] Y) {N : Submodule ℝ Y}
    (h : ∀ i z, T (v z) (u i) ∈ N) {x : X} {e : E}
    (hx : x ∈ span ℝ (range v)) (he : e ∈ span ℝ (range u)) :
    T x e ∈ N := by
  have hs : span ℝ (range u) ≤ N.comap (T x).toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hs' : span ℝ (range v) ≤ N.comap (T.flip (u i)).toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact h i z
    exact hs' hx
  exact hs he

end MovingExceptions.Motion
