import DependentRotations.WeakOrbitMinimum

/-!
# Every conjugacy orbit meets the image of the same bracket map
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

theorem orbit_slice (hc : ∀ y, Continuous fun g : K => ρ g y)
    (h : Plane T) (he : bracketPlane ρ H = T)
    {A : Op} (r : Regular T A) (hx : X ∈ T) :
    ∃ g : H, conjOp ρ g.val X ∈ image T A := by
  obtain ⟨P,s⟩ := h.split r.1
  obtain ⟨g,hg⟩ := orbit_minimum hc s hx
  let Z := conjOp ρ g.val X
  have hz : Z ∈ T := tangentPlane_conj hx g.val
  have hm (Y : Op) (hy : Y ∈ T) : form (P Z) (adj Y Z) = 0 ∧
      moment (P Z) Y Z ≤ form (P (adj Y Z)) (P (adj Y Z)) :=
    bracket_minimum hg (he.symm ▸ hy)
  have hv := h.vanish_gradient (s.mem hz) hz (fun Y hy => (hm Y hy).1)
  have hh := s.zero_of_stationary h r hz hv (fun Y hy => (hm Y hy).2)
  have hw := s.residue hz
  rw [hh,sub_zero] at hw
  exact ⟨g,hw⟩

end DependentRotations.Mixing.Single
