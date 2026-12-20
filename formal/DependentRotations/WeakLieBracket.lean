import DependentRotations.WeakSkew

/-!
# Bilinear extension from unit brackets to brackets in the tangent span
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K} {X Y : E →L[ℝ] E}

theorem bracket_mem_of_planes (hx : X ∈ tangentPlane ρ H) (hy : Y ∈ tangentPlane ρ H) :
    X*Y-Y*X ∈ bracketPlane ρ H := by
  unfold tangentPlane at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem X Y hx hy =>
    exact Submodule.subset_span (s := tangentBrackets ρ H) ⟨X,hx,Y,hy,rfl⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ =>
    rw [add_mul,mul_add,add_sub_add_comm]
    exact (bracketPlane ρ H).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact (bracketPlane ρ H).add_mem h₁ h₂
  | smul_left a _ _ _ _ h =>
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (bracketPlane ρ H).smul_mem a h
  | smul_right a _ _ _ _ h =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact (bracketPlane ρ H).smul_mem a h

end DependentRotations.Mixing
