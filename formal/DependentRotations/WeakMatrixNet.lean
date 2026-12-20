import DependentRotations.WeakNoCentral

/-!
# Equal-count short nets for compact matrix groups

There is no Lie-group, bracket, or approximation hypothesis. The first
version only needs an open identity component, the second a kernel inside
the identity component, and the third a faithful representation.
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq α] (ρ : K →* (E ≃ₗᵢ[ℝ] E)) {v : α → K}

local notation "H" => closedDerived K

theorem closedDerived_local (hc : ∀ y, Continuous fun g : K => ρ g y) :
    ∃ A η : ℝ, 0 ≤ A ∧ 0 < η ∧
      LocalBrackets H (rotationDist ρ) (finrank ℝ (tangentPlane ρ H)) A η := by
  rw [← closedDerived_plane_eq ρ hc]
  exact local_of_tangent_span ρ H (closedDerived_spanned ρ hc)

variable [CompactSpace K]

theorem compact_nets_of_open (hc : ∀ y, Continuous fun g : K => ρ g y)
    (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (H).subtype
      (fun g h : H => rotationDist ρ g h) v b := by
  obtain ⟨_,_,ha,he,hl⟩ := closedDerived_local ρ hc
  exact rotation_short_nets_of_open ρ ho hv hc hl ha he

variable [T2Space K]

theorem compact_nets_of_kernel (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hk : ρ.ker ≤ Subgroup.connectedComponentOfOne K)
    (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (H).subtype
      (fun g h : H => rotationDist ρ g h) v b :=
  tangent_short_nets ρ hv hc hk (closedDerived_spanned ρ hc)

theorem compact_matrix_nets (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (H).subtype
      (fun g h : H => rotationDist ρ g h) v b :=
  tangent_short_nets_faithful ρ hv hc hf (closedDerived_spanned ρ hc)

end DependentRotations.Mixing
