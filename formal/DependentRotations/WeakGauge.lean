import DependentRotations.WeakReverse

/-!
# The quadratic commutator estimate for an orthogonal representation
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K : Type*} [Group K]

structure BracketDistance (d : K → K → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ a x y, d (a*x) (a*y) = d x y
  right : ∀ a x y, d (x*a) (y*a) = d x y
  quadratic : ∀ x y, d ⁅x,y⁆ 1 ≤ 2 * d x 1 * d y 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem rotationOp_one : rotationOp ρ 1 = 1 := by
  ext x
  change ρ 1 x = x
  rw [map_one]
  rfl

theorem rotationOp_mul (x y : K) :
    rotationOp ρ (x*y) = rotationOp ρ x * rotationOp ρ y := by
  ext z
  change ρ (x*y) z = ρ x (ρ y z)
  rw [map_mul]
  rfl

theorem rotation_quadratic (x y : K) :
    rotationDist ρ ⁅x,y⁆ 1 ≤ 2 * rotationDist ρ x 1 * rotationDist ρ y 1 := by
  have h : ⁅x,y⁆ * (y*x) = x*y := by rw [commutatorElement_def]; group
  rw [← rotation_right ρ (y*x) ⁅x,y⁆ 1,h,one_mul]
  simp only [rotationDist, rotationOp_mul, rotationOp_one]
  let a := rotationOp ρ x
  let b := rotationOp ρ y
  have hab : a*b - b*a = (a-1)*(b-1) - (b-1)*(a-1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  change ‖a*b - b*a‖ ≤ 2 * ‖a-1‖ * ‖b-1‖
  rw [hab]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  exact le_of_eq (by ring)

theorem rotation_bracket_distance : BracketDistance (rotationDist ρ) where
  nonneg _ _ := norm_nonneg _
  diag _ := by rw [rotationDist, sub_self, norm_zero]
  symm _ _ := norm_sub_rev _ _
  triangle _ _ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  left := rotation_left ρ
  right := rotation_right ρ
  quadratic := rotation_quadratic ρ

end DependentRotations.Mixing
