import EntropySecondOrder.Frame

/-!
# The cost of using the first diagonal entry for the lowest eigenvalue

A square completion handles vectors near the first direction. The averaged
inequality controls the regime in which the noise has a low score.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Frame

variable (P : Frame E) {A dA : E →L[ℝ] E}

private theorem unit_speed (h : Contraction A) (w : E) (hw : ⟪w,w⟫ = 1) :
    2 * P.f A / 3 ≤ ⟪P.speed A w,w⟫ := by
  let a := ⟪P.e,w⟫
  have h₁ := h.upper (P.e - (3 * a) • w)
  have h₂ := h.nonneg (P.e - a • w)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, P.dot, hw,
    real_inner_comm P.e w, ← h.symm P.e w, real_inner_comm (A P.e) w] at h₁ h₂
  have ha : 0 ≤ 1 - a^2 := sub_nonneg.mpr ((P.mode w).trans_eq hw)
  have hb := mul_nonneg ha (sub_nonneg.mpr (h.upper w))
  rw [hw] at hb
  have hg := P.gap w
  rw [hw] at hg
  unfold f x speed
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, h.symm w, hw]
  dsimp [a] at h₁ h₂ hb
  linarith only [h₁,h₂,hg,hb]

theorem basic_speed (h : Contraction A) (v : E) :
    (2 * P.f A / 3) * ⟪v,v⟫ ≤ ⟪P.speed A v,v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hnorm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hw : ⟪w,w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hnorm, one_pow]
  have he : v = ‖v‖ • w := by simp [w,hv]
  have hs : P.speed A v = ‖v‖ • P.speed A w := by
    conv => lhs; rw [he]
    simp only [speed, map_smul, smul_sub, smul_add, smul_comm (2 : ℝ) ‖v‖]
  rw [hs]
  have H := mul_le_mul_of_nonneg_left (P.unit_speed h w hw) (sq_nonneg ‖v‖)
  rw [real_inner_self_eq_norm_sq, real_inner_smul_left]
  have hvec := congrArg (fun t : E => ⟪P.speed A w,t⟫) he
  dsimp only at hvec
  rw [real_inner_smul_right] at hvec
  rw [hvec]
  linarith only [H]

theorem loss_bounds (h : Contraction A) {y : ℝ} (hy : P.Average A y) :
    0 ≤ P.loss A y ∧ P.loss A y ≤ 2 * P.f A / 3 := by
  have h₁ := hy P.e
  rw [P.first, P.dot] at h₁
  have h₂ := (h.upper P.e).trans_eq P.dot
  unfold loss f x
  exact ⟨le_min (by linarith) (by linarith),min_le_right _ _⟩

theorem speed_bound (h : Contraction A) {y : ℝ} (hy : P.Average A y) (v : E) :
    2 * (P.f A - P.loss A y) * ⟪v,v⟫ ≤ ⟪P.speed A v,v⟫ := by
  have hu := P.basic_speed h v
  have h₀ : 0 ≤ P.f A := sub_nonneg.mpr ((h.upper P.e).trans_eq P.dot)
  unfold loss
  rcases le_total (2*y-P.x A) (2 * P.f A / 3) with h₁ | h₁
  · rw [min_eq_left h₁]
    by_cases h₂ : y ≤ 1/2
    · have hz := mul_nonneg (sub_nonneg.mpr (show 2*y ≤ 1 by linarith))
        (sub_nonneg.mpr (P.base v))
      unfold speed f
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, h.symm]
      linarith only [hz,hy v]
    · have hn : 0 ≤ (2*P.f A/3)*⟪v,v⟫ :=
        mul_nonneg (by linarith) real_inner_self_nonneg
      apply le_trans _ (hn.trans hu)
      apply mul_nonpos_of_nonpos_of_nonneg _ real_inner_self_nonneg
      unfold f
      linarith
  · rw [min_eq_right h₁]
    linarith only [hu]

end Frame

end EntropySecondOrder
