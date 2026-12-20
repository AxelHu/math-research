import DependentRotations.WeakTangentPower

/-!
# A third-order error bound for a small group commutator
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem displacement_commutator_identity (x y : K) :
    displacement ρ ⁅x,y⁆ - (displacement ρ x * displacement ρ y -
      displacement ρ y * displacement ρ x) = -(displacement ρ ⁅x,y⁆ * displacement ρ (y*x)) := by
  have he : ⁅x,y⁆ * (y*x) = x*y := by rw [commutatorElement_def]; group
  have ht := congrArg (displacement ρ) he
  rw [displacement_mul,displacement_mul ρ x y] at ht
  calc
    _ = (displacement ρ ⁅x,y⁆ + displacement ρ (y*x) +
          displacement ρ ⁅x,y⁆ * displacement ρ (y*x)) -
        (displacement ρ x + displacement ρ y + displacement ρ x * displacement ρ y) -
        displacement ρ ⁅x,y⁆ * displacement ρ (y*x) := by
          rw [displacement_mul ρ y x]
          abel
    _ = _ := by rw [ht,sub_self,zero_sub]

theorem displacement_commutator_bound {x y : K} {t : ℝ}
    (hx : ‖displacement ρ x‖ ≤ t) (hy : ‖displacement ρ y‖ ≤ t) :
    ‖displacement ρ ⁅x,y⁆‖ ≤ 2*t^2 := by
  have hp := (norm_nonneg _).trans hx
  rw [displacement_norm]
  apply (rotation_quadratic ρ _ _).trans
  rw [← displacement_norm,← displacement_norm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy
    (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem displacement_commutator_defect {x y : K} {t : ℝ}
    (hx : ‖displacement ρ x‖ ≤ t) (hy : ‖displacement ρ y‖ ≤ t) :
    ‖displacement ρ ⁅x,y⁆ - (displacement ρ x * displacement ρ y -
      displacement ρ y * displacement ρ x)‖ ≤ 4*t^3 := by
  have ht : ‖displacement ρ (y*x)‖ ≤ t+t := by
    have h := (rotation_bracket_distance ρ).mul_le y 1 x 1
    rw [one_mul,← displacement_norm,← displacement_norm,← displacement_norm] at h
    exact h.trans (add_le_add hy hx)
  rw [displacement_commutator_identity,norm_neg]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (displacement_commutator_bound ρ hx hy) ht
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end DependentRotations.Mixing
