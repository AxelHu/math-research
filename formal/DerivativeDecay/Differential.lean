import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DerivativeDecay.Differential

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The candidate for the normalized conformal second differential at a point. -/
def Z (g v w : E) : E :=
  ⟪g, v⟫ • w + ⟪g, w⟫ • v - ⟪v, w⟫ • g

theorem Z_symmetric (g v w : E) : Z g v w = Z g w v := by
  unfold Z
  rw [real_inner_comm w v, add_comm (⟪g, w⟫ • v)]

/-- The metric identity for the explicit tensor, i.e. existence. -/
theorem Z_metric (g v w u : E) :
    ⟪Z g v w, u⟫ + ⟪w, Z g v u⟫ = 2 * ⟪g, v⟫ * ⟪w, u⟫ := by
  rw [← real_inner_comm w (Z g v u)]
  simp only [Z, inner_sub_left, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm u w]
  ring

/-- Taking the scalar product with an arbitrary test vector, add the identities
    with leading variables v and w and subtract the one with leading variable u. -/
theorem eq_Z_of_symmetric_metric (g : E) (B : E → E → E)
    (hs : ∀ v w, B v w = B w v)
    (hm : ∀ v w u, ⟪B v w, u⟫ + ⟪w, B v u⟫ =
      2 * ⟪g, v⟫ * ⟪w, u⟫) (v w : E) :
    B v w = Z g v w := by
  apply ext_inner_right ℝ
  intro u
  have h₁ := hm v w u
  have h₂ := hm w v u
  have h₃ := hm u v w
  rw [← real_inner_comm w (B v u)] at h₁
  rw [hs w v] at h₂
  rw [hs u v, hs u w] at h₃
  simp only [Z, inner_sub_left, inner_add_left, real_inner_smul_left]
  linarith only [h₁, h₂, h₃]

/-- In the gradient slot the formula collapses without any nonzero hypothesis. -/
theorem Z_with_gradient (g v : E) : Z g v g = ‖g‖ ^ 2 • v := by
  unfold Z
  rw [real_inner_comm v g, real_inner_self_eq_norm_sq, add_comm, add_sub_cancel_right]

theorem Z_gradient_diagonal (g : E) : Z g g g = ‖g‖ ^ 2 • g :=
  Z_with_gradient g g

/-- Removing the scalar part leaves a skew part in the two metric slots. -/
theorem Z_skew_part (g v w u : E) :
    ⟪Z g v w - ⟪g, v⟫ • w, u⟫ =
      -⟪w, Z g v u - ⟪g, v⟫ • u⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  linarith only [Z_metric g v w u]

end DerivativeDecay.Differential
