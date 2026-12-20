import DependentRotations.WeakResidual

/-!
# Local group decomposition from a linear spanning condition

It suffices that the limiting directions be spanned over the reals by
their pairwise matrix brackets. All quantitative estimates are derived.
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

theorem local_of_tangent_span (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ A η : ℝ, 0 ≤ A ∧ 0 < η ∧
      LocalBrackets H (rotationDist ρ) (finrank ℝ (bracketPlane ρ H)) A η := by
  obtain ⟨P,hp,hp',C,hc,hl⟩ := projection_lift ρ H
  let Q := ContinuousLinearMap.id ℝ (E →L[ℝ] E) - P
  have he (U : E →L[ℝ] E) : Q U = U - P U := rfl
  have hq (U : E →L[ℝ] E) : Q (Q U) = Q U := by
    rw [he,he,map_sub,hp,sub_self,sub_zero]
  have hz (X) (hX : X ∈ tangentUnits ρ H) : Q X = 0 := by
    rw [he,hp' X (ht hX),sub_self]
  obtain ⟨s,hs,hu⟩ := annihilator_small (f := fun x : H => displacement ρ x.val)
    Q hz (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨r,hr,hr',hr₁,hr₂⟩ := small_lift_radius Q hc hs
  have hA : C ≤ 2*(1+‖Q‖)*C := by nlinarith [mul_nonneg (norm_nonneg Q) hc]
  refine ⟨_,r,hc.trans hA,hr,?_⟩
  intro x hx
  rw [← displacement_norm] at hx
  obtain ⟨l,hn,hf,hw,herr⟩ := hl (displacement ρ x.val) (hx.trans hr')
  refine ⟨l,hn,?_,?_⟩
  · rw [← displacement_norm]
    exact hf.mono (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
  · have h := residual_absorption Q hc hr₁ hr₂ hq hu x.property
      (bracketProduct_mem l) hx hw
    rw [he,sub_sub_cancel] at h
    apply h.trans
    rw [← displacement_norm]
    apply (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2*(1+‖Q‖))).trans
    exact le_of_eq (by ring)

end DependentRotations.Mixing
