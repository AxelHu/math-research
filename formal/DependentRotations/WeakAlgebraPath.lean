import DependentRotations.WeakOrbitPath

/-!
# Exact double commutator lifting on the algebraic derived group
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "d" => rotationDist ρ
local notation "G" => componentDerived K

universe u

/-- A single pair of first entries, fixed before choosing any index tree or data. -/
theorem algebraic_tree (hc : ∀ y, Continuous fun g : K => ρ g y) (hf : Function.Injective ρ) :
    ∃ M C η : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : G, d a.val 1 + d b.val 1 ≤ M * s ∧
      ∀ (I : Type u) [PartialOrder I] [OrderBot I] (x : I → G) (τ : I → ℝ),
        (∀ i j k : I, i ≤ k → j ≤ k → i ≤ j ∨ j ≤ i) →
        x ⊥ = 1 → τ ⊥ = 0 → (∀ i, τ i ≤ η * s) →
        (∀ i j, i ≤ j → d (x i).val (x j).val ≤ τ j - τ i) →
        ∃ F : I → G × G, F ⊥ = 1 ∧ (∀ i, ⁅a,(F i).1⁆ * ⁅b,(F i).2⁆ = x i) ∧
          ∀ i j, i ≤ j → d (F j).1.val (F i).1.val + d (F j).2.val (F i).2.val ≤
            (C / s) * (τ j - τ i) := by
  rw [derived_eq_closure ρ hc hf.injOn]
  exact uniform_tree ρ hc hf.injOn

end DependentRotations.Mixing.Two
