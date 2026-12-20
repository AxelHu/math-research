import DependentRotations.WeakOpenMatrix

/-!
# Short nets in the compact matrix setting
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [DecidableEq α] {v : α → K} {q : ℕ} {A η : ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem matrix_short_nets
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hk : ρ.ker ≤ Subgroup.connectedComponentOfOne K)
    (hc : LocalBrackets (closedDerived K) (rotationDist ρ) q A η) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (closedDerived K).subtype
      (fun g h : closedDerived K => rotationDist ρ g h) v b :=
  rotation_short_nets_of_open ρ (open_component_of_kernel ρ hr hk) hv hr hc hA hη

theorem faithful_short_nets
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ)
    (hc : LocalBrackets (closedDerived K) (rotationDist ρ) q A η) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (closedDerived K).subtype
      (fun g h : closedDerived K => rotationDist ρ g h) v b :=
  rotation_short_nets_of_open ρ (open_component_of_rotation ρ hr hf) hv hr hc hA hη

end DependentRotations.Mixing
