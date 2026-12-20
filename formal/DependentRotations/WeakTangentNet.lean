import DependentRotations.WeakPerfect

/-!
# Initial density and a qualitative bracket span imply polylogarithmic nets
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [DecidableEq α] {v : α → K}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "H" => closedDerived K

theorem tangent_short_nets (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hk : ρ.ker ≤ Subgroup.connectedComponentOfOne K)
    (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (H).subtype
      (fun g h : H => rotationDist ρ g h) v b := by
  obtain ⟨_,_,ha,he,hc⟩ := local_of_tangent_span ρ H ht
  exact matrix_short_nets ρ hv hr hk hc ha he

theorem tangent_short_nets_faithful (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y) (hf : Function.Injective ρ)
    (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (H).subtype
      (fun g h : H => rotationDist ρ g h) v b := by
  obtain ⟨_,_,ha,he,hc⟩ := local_of_tangent_span ρ H ht
  exact faithful_short_nets ρ hv hr hf hc ha he

end DependentRotations.Mixing
