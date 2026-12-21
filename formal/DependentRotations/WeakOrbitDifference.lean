import DependentRotations.WeakOrbitSlope

/-!
# A two-sided finite difference inequality at an orbit minimum
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {B : E →L[ℝ] E} {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

def Rise (P : Op →L[ℝ] Op) (B V : Op) : Prop :=
  0 ≤ 2 * form B V + form (P V) (P V)

theorem Rise.first {g : K} (h : Rise P B (shift ρ g Z))
    (hp : 0 < ‖displacement ρ g‖) :
    0 ≤ 2 * form B (slope ρ g Z) +
      ‖displacement ρ g‖ * form (P (slope ρ g Z)) (P (slope ρ g Z)) := by
  apply nonneg_of_mul_nonneg_right _ hp
  unfold Rise at h
  rw [← slope_scale ρ hp,map_smul,map_smul,form_smul,smul_eq_mul] at h
  linarith

theorem Rise.second {g : K} (h : Rise P B (shift ρ g Z))
    (hi : Rise P B (shift ρ g⁻¹ Z)) (hp : 0 < ‖displacement ρ g‖) :
    2 * form (slope ρ g B) (slope ρ g Z) ≤
      form (P (slope ρ g Z)) (P (slope ρ g Z)) +
      form (P (slope ρ g⁻¹ Z)) (P (slope ρ g⁻¹ Z)) := by
  have hh : 2 * form (shift ρ g B) (shift ρ g Z) ≤
      form (P (shift ρ g Z)) (P (shift ρ g Z)) +
      form (P (shift ρ g⁻¹ Z)) (P (shift ρ g⁻¹ Z)) := by
    unfold Rise at h hi
    linarith [shift_pair ρ g B Z]
  have hp' : 0 < ‖displacement ρ g⁻¹‖ := by rw [displacement_inverse_norm]; exact hp
  rw [← slope_scale ρ hp,← slope_scale ρ hp Z,← slope_scale ρ hp' Z,displacement_inverse_norm] at hh
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith

end DependentRotations.Mixing.Single
