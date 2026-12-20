import DependentRotations.WeakAbsorb

/-!
# Transverse absorption for the actual group residual
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}

theorem bracketProduct_mem (l : List (H × H)) : bracketProduct l ∈ H := by
  induction l with
  | nil => exact H.one_mem
  | cons p l ih =>
    change ⁅p.1.val,p.2.val⁆ * bracketProduct l ∈ H
    apply H.mul_mem _ ih
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem p.1.property p.2.property)
      (H.inv_mem p.1.property)) (H.inv_mem p.2.property)

theorem residual_absorption (Q : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))
    {A η r : ℝ} (ha : 0 ≤ A) (hr : (1+A)*r ≤ η) (hr' : ‖Q‖ * (A*r) ≤ 1/4)
    (hp : ∀ U, Q (Q U) = Q U)
    (hq : ∀ x : H, ‖displacement ρ x.val‖ ≤ η →
      ‖Q (displacement ρ x.val)‖ ≤ (1/4)*‖displacement ρ x.val‖)
    {x z : K} (hx : x ∈ H) (hz : z ∈ H)
    (hu : ‖displacement ρ x‖ ≤ r) (hw : ‖displacement ρ z‖ ≤ A * ‖displacement ρ x‖) :
    rotationDist ρ z x ≤ 2*(1+‖Q‖) *
      ‖displacement ρ z - (displacement ρ x - Q (displacement ρ x))‖ := by
  let v : H := ⟨x*z⁻¹,H.mul_mem hx (H.inv_mem hz)⟩
  have hU : displacement ρ x = displacement ρ v.val + displacement ρ z +
      displacement ρ v.val * displacement ρ z := by
    rw [← displacement_mul,show v.val * z = x from inv_mul_cancel_right _ _]
  have he : ‖displacement ρ v.val‖ = ‖displacement ρ x - displacement ρ z‖ := by
    rw [displacement_norm,displacement_sub,← rotation_right ρ z v.val 1,one_mul,
      show v.val * z = x from inv_mul_cancel_right _ _]
  have hv : ‖displacement ρ v.val‖ ≤ η := by
    rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add le_rfl hw).trans
    rw [← one_add_mul]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hr
  have hW := hw.trans (mul_le_mul_of_nonneg_left hu ha)
  rw [← displacement_sub]
  exact absorb_transverse Q hU (hp _) he (hq v hv)
    ((mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans hr')

end DependentRotations.Mixing
