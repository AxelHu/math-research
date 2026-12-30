module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The common extension and flag graph equation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Module

variable {K H G J : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup G] [Module K G]
    [AddCommGroup J] [Module K J]

/-- The full space H consists of extension blocks, G records classes modulo
changes of integral splitting, and J is the quotient by maps of flags. -/
def flagEquation (σ : G →ₗ[K] H) (π : H →ₗ[K] J) (D : J →ₗ[K] J) :
    G × J →ₗ[K] J :=
  (π.comp σ).coprod D

/-- A section and the changes of splitting cover every block. Surjectivity
survives the coupled flag equation, including coincident end spectra. -/
theorem flagEquation_onto (σ : G →ₗ[K] H) (π : H →ₗ[K] J) (D : J →ₗ[K] J)
    (δ : H →ₗ[K] H) (hπ : Function.Surjective π)
    (hc : ∀ x, D (π x) = π (δ x))
    (hs : ∀ x, ∃ g u, x = σ g + δ u) :
    Function.Surjective (flagEquation σ π D) := by
  intro y
  obtain ⟨x, rfl⟩ := hπ y
  obtain ⟨g, u, rfl⟩ := hs x
  refine ⟨(g, π u), ?_⟩
  change π (σ g) + D (π u) = _
  rw [hc, map_add]

theorem flagEquation_dimension [FiniteDimensional K G] [FiniteDimensional K J]
    (σ : G →ₗ[K] H) (π : H →ₗ[K] J) (D : J →ₗ[K] J)
    (δ : H →ₗ[K] H) (hπ : Function.Surjective π)
    (hc : ∀ x, D (π x) = π (δ x)) (hs : ∀ x, ∃ g u, x = σ g + δ u) :
    finrank K (LinearMap.ker (flagEquation σ π D)) = finrank K G := by
  have h := (flagEquation σ π D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (flagEquation_onto σ π D δ hπ hc hs),
    finrank_top, Module.finrank_prod] at h
  omega

/-- A linear section of the cokernel has the needed covering property. -/
theorem section_covers (δ : H →ₗ[K] H) (ρ : H →ₗ[K] G) (σ : G →ₗ[K] H)
    (hk : LinearMap.ker ρ = LinearMap.range δ) (hσ : ∀ g, ρ (σ g) = g) :
    ∀ x, ∃ g u, x = σ g + δ u := by
  intro x
  have h : x - σ (ρ x) ∈ LinearMap.ker ρ :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hσ, sub_self])
  rw [hk] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨ρ x, u, by rw [hu, add_sub_cancel]⟩

end Rectangles

end
end CommutingLifts
