import MovingExceptions.KernelChart

/-! A row at an arbitrary continuation can be used in place of the
row at the original source representative. The gain from the size
of the parameter cell absorbs a first-order change of row. -/
noncomputable section
namespace MovingExceptions.Strips
open scoped RealInnerProductSpace
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem continuation {A : X →L[ℝ] Y} {Q : E →L[ℝ] X →L[ℝ] Y} {V : E →L[ℝ] Y}
    {z : X} {θ : Y} {x : E} {s B C D H : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hx : ‖x‖ ≤ B*s) (hz : ‖z‖ ≤ 1) (hθ : ‖θ‖ ≤ H)
    (ht : ‖A - Q x‖ ≤ C*‖x‖^2) (hv : ‖V - Q.flip z‖ ≤ D*s) :
    |⟪θ,V x⟫ - ⟪θ,A z⟫| ≤ H*(D*B+C*B^2)*s^2 := by
  have h1 : ‖V x - Q x z‖ ≤ D*s*(B*s) := by
    exact ((V - Q.flip z).le_opNorm x).trans (mul_le_mul hv hx (norm_nonneg _) (mul_nonneg hd hs))
  have h2 : ‖A z - Q x z‖ ≤ C*(B*s)^2 := by
    apply ((A - Q x).le_opNorm z).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hz).trans
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hc)
  have h₀ : 0 ≤ H := (norm_nonneg _).trans hθ
  rw [← inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  calc
    _ ≤ H * (D*s*(B*s) + C*(B*s)^2) := by
      apply mul_le_mul hθ _ (norm_nonneg _) h₀
      apply (norm_sub_le_norm_sub_add_norm_sub _ (Q x z) _).trans
      rw [norm_sub_rev (Q x z) (A z)]
      exact add_le_add h1 h2
    _ = _ := by ring

end MovingExceptions.Strips
