import DependentRotations.WeakOrbitSlice

/-!
# A bounded single-bracket representation, including dimension zero
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H]
  [FiniteDimensional ℝ E] [H.Normal]

local notation "T" => tangentPlane ρ H

def WidthOne (S : Submodule ℝ Op) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, adj Y Z = X ∧ ‖Y‖ * ‖Z‖ ≤ C * ‖X‖

theorem tangent_width (hc : ∀ y, Continuous fun g : K => ρ g y)
    (h : Plane T) (he : bracketPlane ρ H = T) :
    WidthOne T := by
  obtain ⟨A,r⟩ := h.regular
  obtain ⟨L,hL,hl⟩ := h.image_inverse r.1
  refine ⟨‖A‖ * ‖L‖,by positivity,?_⟩
  intro X hx
  obtain ⟨g,hg⟩ := orbit_slice hc h he r hx
  let U := L (conjOp ρ g.val X)
  have hu : U ∈ T := h.image_le r.1 (hL _)
  have ha : adj A U = conjOp ρ g.val X := hl _ hg
  refine ⟨conjOp ρ g.val⁻¹ A,tangentPlane_conj r.1 _,conjOp ρ g.val⁻¹ U,
    tangentPlane_conj hu _,?_,?_⟩
  · rw [← conjOp_adj,ha,← conjOp_mul,inv_mul_cancel,conjOp_one]
  · have hU : ‖U‖ ≤ ‖L‖ * ‖X‖ :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (conjOp_norm_le ρ _ _) (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul (conjOp_norm_le ρ _ _) ((conjOp_norm_le ρ _ _).trans hU)
      (norm_nonneg _) (norm_nonneg _)

theorem derived_width [CompactSpace K] (hc : ∀ y, Continuous fun g : K => ρ g y) :
    WidthOne (tangentPlane ρ (closedDerived K)) := by
  haveI : (closedDerived K).Normal := closedDerived_normal
  haveI : CompactSpace (closedDerived K) := closedDerived_compact
  exact tangent_width hc (derived_plane ρ hc) (closedDerived_plane_eq ρ hc)

end DependentRotations.Mixing.Single
