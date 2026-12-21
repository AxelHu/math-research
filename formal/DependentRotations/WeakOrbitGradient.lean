import DependentRotations.WeakOrbitLimit

/-!
# The first and second variation conditions in the entire tangent plane
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {B : E →L[ℝ] E} {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

variable [FiniteDimensional ℝ E]

theorem bracket_minimum (hr : ∀ g : H, Rise P B (shift ρ g.val Z))
    (hy : Y ∈ bracketPlane ρ H) :
    form B (adj Y Z) = 0 ∧ moment B Y Z ≤ form (P (adj Y Z)) (P (adj Y Z)) := by
  by_cases hn : Y = 0
  · simp [hn,moment]
  obtain ⟨he,hm⟩ := unit_minimum hr (bracket_direction hy hn)
  have ht := scale_direction (norm_pos_iff.mpr hn)
  generalize hV : unitDirection Y = V at *
  rw [← ht,moment_smul,map_smul,LinearMap.smul_apply,map_smul,he,smul_zero]
  rw [map_smul P,form_smul]
  exact ⟨rfl,mul_le_mul_of_nonneg_left hm (sq_nonneg _)⟩

theorem Plane.vanish_gradient {T : Submodule ℝ Op} (h : Plane T) (hb : B ∈ T)
    (hz : Z ∈ T) (hv : ∀ Y ∈ T, form B (adj Y Z) = 0) :
    adj B Z = 0 := by
  by_contra hn
  have hm := h.stable hb hz
  have hh := form_positive (h.skew hm) hn
  rw [form_adj,adj_swap Z,map_neg,hv _ hm,neg_zero] at hh
  exact hh.false

end DependentRotations.Mixing.Single
