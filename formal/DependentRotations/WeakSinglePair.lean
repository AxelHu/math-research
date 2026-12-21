import DependentRotations.WeakSingleLocal

/-!
# The two small factors in the local correction
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

variable [FiniteDimensional ℝ E] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

local notation "H" => closedDerived K
local notation "d" => rotationDist ρ

theorem derived_correction (hc : ∀ y, Continuous fun g : K => ρ g y) :
    ∃ A η : ℝ, 0 ≤ A ∧ 0 < η ∧ ∀ δ : ℝ, δ ≤ η → ∀ x : H,
      d x 1 ≤ δ → ∃ a b : H,
        d a 1 ≤ A * Real.sqrt δ ∧ d b 1 ≤ A * Real.sqrt δ ∧
        d ⁅a.val,b.val⁆ x ≤ A * δ * Real.sqrt δ := by
  obtain ⟨A,η,ha,he,h⟩ := derived_local_one hc
  refine ⟨A,η,ha,he,?_⟩
  intro δ hδ x hx
  have hd := rotation_bracket_distance ρ
  obtain ⟨l,hl,hs,hr⟩ := h.at_scale hd ha hδ x hx
  match l with
  | [] =>
    have hz : d (1:H).val 1 ≤ A * Real.sqrt δ := by
      rw [Subgroup.coe_one,hd.diag]
      positivity
    refine ⟨1,1,hz,hz,?_⟩
    simpa [bracketProduct,commutatorElement_def] using hr
  | [p] =>
    obtain ⟨h₁,h₂⟩ := hs p List.mem_cons_self
    refine ⟨p.1,p.2,h₁,h₂,?_⟩
    simpa [bracketProduct] using hr
  | _ :: _ :: _ => simp at hl

end DependentRotations.Mixing.Single
