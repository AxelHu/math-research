import DependentRotations.WeakBracketDirection

/-!
# The orthogonal conjugation action on the matrix algebra
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

def conjOp (g : K) : Op →ₗ[ℝ] Op where
  toFun X := rotationOp ρ g * X * rotationOp ρ g⁻¹
  map_add' := by intro X Y; rw [mul_add,add_mul]
  map_smul' := by intro t X; rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem conjOp_apply (g : K) (X : Op) : conjOp ρ g X =
    rotationOp ρ g * X * rotationOp ρ g⁻¹ := rfl

theorem conjOp_one (X : Op) : conjOp ρ 1 X = X := by
  rw [conjOp_apply,inv_one,rotationOp_one,one_mul,mul_one]

theorem conjOp_mul (g k : K) (X : Op) :
    conjOp ρ (g*k) X = conjOp ρ g (conjOp ρ k X) := by
  simp only [conjOp_apply,rotationOp_mul,mul_inv_rev,mul_assoc]

theorem conjOp_product (g : K) (X Y : Op) :
    conjOp ρ g (X * Y) = conjOp ρ g X * conjOp ρ g Y := by
  simp only [conjOp_apply,mul_assoc]
  rw [← mul_assoc (rotationOp ρ g⁻¹) (rotationOp ρ g),← rotationOp_mul,inv_mul_cancel,
    rotationOp_one,one_mul]

theorem conjOp_adj (g : K) (X Y : Op) :
    conjOp ρ g (adj X Y) = adj (conjOp ρ g X) (conjOp ρ g Y) := by
  rw [adj_apply,map_sub,conjOp_product,conjOp_product,adj_apply]

theorem conjOp_form (g : K) (X Y : Op) :
    form (conjOp ρ g X) (conjOp ρ g Y) = form X Y := by
  rw [form_apply,← conjOp_product,conjOp_apply,opTrace_comm,← mul_assoc,
    ← rotationOp_mul,inv_mul_cancel,rotationOp_one,one_mul,form_apply]

theorem conjOp_norm_le (g : K) (X : Op) : ‖conjOp ρ g X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖ρ g (X (ρ g⁻¹ x))‖ ≤ _
  rw [(ρ g).norm_map]
  simpa only [(ρ g⁻¹).norm_map] using X.le_opNorm (ρ g⁻¹ x)

end DependentRotations.Mixing.Single
