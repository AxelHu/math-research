import DependentRotations.WeakLead

/-!
# Signed coefficients with a single pair of small factors
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

def tangentBrackets : Set (E →L[ℝ] E) :=
  {Z | ∃ X ∈ tangentUnits ρ H, ∃ Y ∈ tangentUnits ρ H, Z = X*Y - Y*X}

variable {ρ H} {X Y Z : E →L[ℝ] E}

theorem nonneg_bracket (hX : X ∈ tangentUnits ρ H) (hY : Y ∈ tangentUnits ρ H)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ a b : H, rotationDist ρ a.val 1 ≤ Real.sqrt u ∧ rotationDist ρ b.val 1 ≤ Real.sqrt u ∧
      ‖displacement ρ ⁅a.val,b.val⁆‖ ≤ 2*u ∧
      ‖displacement ρ ⁅a.val,b.val⁆ - u • (X*Y - Y*X)‖ ≤ 16*u*Real.sqrt u := by
  obtain ⟨a,b,ha,hb,he⟩ := tangent_bracket_leading hX hY (Real.sqrt_nonneg u)
  have hc := displacement_commutator_bound ρ ha hb
  rw [Real.sq_sqrt hu] at hc
  rw [pow_succ (Real.sqrt u) 2,Real.sq_sqrt hu,← mul_assoc] at he
  rw [displacement_norm] at ha hb
  exact ⟨a,b,ha,hb,hc,he⟩

theorem signed_bracket (hZ : Z ∈ tangentBrackets ρ H) (u : ℝ) :
    ∃ a b : H, rotationDist ρ a.val 1 ≤ Real.sqrt |u| ∧
      rotationDist ρ b.val 1 ≤ Real.sqrt |u| ∧ ‖displacement ρ ⁅a.val,b.val⁆‖ ≤ 2*|u| ∧
      ‖displacement ρ ⁅a.val,b.val⁆ - u • Z‖ ≤ 16 * |u| * Real.sqrt |u| := by
  obtain ⟨X,hX,Y,hY,rfl⟩ := hZ
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    exact nonneg_bracket hX hY hu
  · have he : u • (X*Y - Y*X) = |u| • (Y*X - X*Y) := by
      rw [abs_of_nonpos hu,neg_smul,← smul_neg,neg_sub]
    rw [he]
    exact nonneg_bracket hY hX (abs_nonneg _)

end DependentRotations.Mixing
