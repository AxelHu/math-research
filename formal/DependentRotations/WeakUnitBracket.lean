import DependentRotations.WeakWidthOne

/-!
# Normalize the two factors separately and keep their product as the scale
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

def UnitWidth (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K) (C : ℝ) : Prop :=
  ∀ X ∈ bracketPlane ρ H, X ≠ 0 → ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * ‖X‖ ∧
    ∃ V ∈ tangentBrackets ρ H, u • V = X

theorem normalized_width (hw : WidthOne (bracketPlane ρ H)) :
    ∃ C : ℝ, 0 ≤ C ∧ UnitWidth ρ H C := by
  obtain ⟨C,hc,h⟩ := hw
  refine ⟨C,hc,?_⟩
  intro X hx hn
  obtain ⟨Y,hy,Z,hz,rfl,hs⟩ := h X hx
  have hy' : Y ≠ 0 := by intro hY; simp [hY] at hn
  have hz' : Z ≠ 0 := by intro hZ; simp [hZ] at hn
  refine ⟨‖Y‖ * ‖Z‖,by positivity,hs,adj (unitDirection Y) (unitDirection Z),
    ⟨_,bracket_direction hy hy',_,bracket_direction hz hz',rfl⟩,?_⟩
  have he : adj (‖Y‖ • unitDirection Y) (‖Z‖ • unitDirection Z) = adj Y Z := by
    rw [scale_direction (norm_pos_iff.mpr hy'),scale_direction (norm_pos_iff.mpr hz')]
  simpa only [map_smul,LinearMap.smul_apply,smul_smul,mul_comm ‖Z‖ ‖Y‖] using he

omit [FiniteDimensional ℝ E] in
theorem UnitWidth.move {C : ℝ} (h : UnitWidth ρ H C)
    (hx : X ∈ bracketPlane ρ H) (hn : X ≠ 0) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * ‖X‖ ∧ ∃ a b : H,
      rotationDist ρ a.val 1 ≤ Real.sqrt u ∧ rotationDist ρ b.val 1 ≤ Real.sqrt u ∧
      ‖displacement ρ ⁅a.val,b.val⁆‖ ≤ 2*u ∧
      ‖displacement ρ ⁅a.val,b.val⁆ - X‖ ≤ 16*u*Real.sqrt u := by
  obtain ⟨u,hu,hs,V,hv,he⟩ := h X hx hn
  obtain ⟨Y,hy,Z,hz,rfl⟩ := hv
  refine ⟨u,hu,hs,?_⟩
  rw [← he]
  exact nonneg_bracket hy hz hu

end DependentRotations.Mixing.Single
