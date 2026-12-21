import CutOverlaps.SignalRelative

/-! Recover a map by two observed images when the common suffix
makes the two outer maps close to affine. No direction of a
derivative needs to be recorded. -/

noncomputable section
namespace CutOverlaps.Anchor

variable {𝕜 : Type*} [RCLike 𝕜]

theorem chord (P Q V : 𝕜 → 𝕜) (a b z c d : 𝕜) {E M : ℝ}
    (nn : 0 ≤ M)
    (left : dist (P a) (Q a) ≤ E) (right : dist (P b) (Q b) ≤ E)
    (ratio : dist (V z) (V a) ≤ M * dist (V b) (V a))
    (first : ∀ y, y = b ∨ y = z →
      ‖P y - P a - (V y-V a)*c‖ ≤ E)
    (second : ∀ y, y = b ∨ y = z →
      ‖Q y - Q a - (V y-V a)*d‖ ≤ E) :
    dist (P z) (Q z) ≤ (3+4*M)*E := by
  rw [dist_eq_norm] at left right ⊢
  rw [dist_eq_norm,dist_eq_norm] at ratio
  let Δ (y : 𝕜) := P y-Q y
  let S (y : 𝕜) := (V y-V a)*(c-d)
  have remainder (y : 𝕜) (hy : y = b ∨ y = z) :
      ‖Δ y - Δ a - S y‖ ≤ E+E := by
    rw [show Δ y - Δ a - S y =
      (P y - P a - (V y-V a)*c) - (Q y - Q a - (V y-V a)*d) by
      unfold Δ S; ring]
    exact (norm_sub_le _ _).trans (add_le_add (first y hy) (second y hy))
  have slope : ‖S b‖ ≤ 4*E := by
    have triangle := norm_sub_le (Δ b - Δ a) (Δ b - Δ a - S b)
    rw [sub_sub_cancel] at triangle
    have both : ‖Δ b - Δ a‖ ≤ E+E :=
      (norm_sub_le _ _).trans (add_le_add right left)
    linarith only [triangle,both,remainder b (Or.inl rfl)]
  have extension : ‖S z‖ ≤ M*(4*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left slope nn)
    unfold S
    rw [norm_mul,norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ratio (norm_nonneg _)
  have recover := norm_add_le (Δ z - Δ a - S z) (S z)
  rw [sub_add_cancel] at recover
  have add := norm_add_le (Δ z - Δ a) (Δ a)
  rw [sub_add_cancel] at add
  change ‖Δ z‖ ≤ _
  change ‖Δ a‖ ≤ E at left
  linarith only [extension,remainder z (Or.inr rfl),recover,add,left]

end CutOverlaps.Anchor
