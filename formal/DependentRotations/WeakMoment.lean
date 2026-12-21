import DependentRotations.WeakAdjointOrth

/-!
# The quadratic moment and its variation in a commuting direction
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

def moment (B Y U : Op) : ℝ := form (adj Y B) (adj Y U)

theorem moment_smul (B Y U : Op) (t : ℝ) :
    moment B (t • Y) U = t^2 * moment B Y U := by
  simp only [moment,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem form_smul (Y : Op) (t : ℝ) : form (t • Y) (t • Y) = t^2 * form Y Y := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem moment_add (B Y U V : Op) : moment B Y (U+V) = moment B Y U + moment B Y V := by
  rw [moment,moment,moment,map_add,map_add]

theorem form_variation (Y A : Op) (t : ℝ) :
    form (Y + t • adj A Y) (Y + t • adj A Y) =
      form Y Y + t^2 * form (adj A Y) (adj A Y) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    form_tangent,form_comm (adj A Y) Y]
  ring

theorem mixed_moment (ha : adj A B = 0) (Y U : Op) :
    form (adj (adj A Y) B) (adj Y U) + form (adj Y B) (adj (adj A Y) U)
      = -moment B Y (adj A U) := by
  have he := jacobi A Y B
  rw [ha,map_zero,add_zero] at he
  rw [← he,form_move,jacobi,map_add,moment]
  ring

theorem moment_variation (ha : adj A B = 0) (Y U : Op) (t : ℝ) :
    moment B (Y + t • adj A Y) U =
      moment B Y U - t * moment B Y (adj A U) + t^2 * moment B (adj A Y) U := by
  rw [sub_eq_add_neg,← mul_neg,← mixed_moment ha]
  simp only [moment,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end DependentRotations.Mixing.Single
