import DependentRotations.WeakPerfectDerived

/-!
# The exact pair and equal-count net on the algebraic derived group
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open scoped commutatorElement

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "D" => componentDerived K
local notation "d" => rotationDist ρ

theorem algebraic_pair (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : D, d a.val 1 + d b.val 1 ≤ C*s ∧
      ∀ x : D, d x.val 1 ≤ s^2 → ∃ u v : D, d u.val 1 + d v.val 1 ≤ C*s ∧
        ⁅a,u⁆ * ⁅b,v⁆ = x := by
  rw [derived_eq_closure ρ hc hf.injOn]
  exact exact_pair ρ hc hf.injOn

theorem algebraic_properties (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) :
    IsClosed (D : Set K) ∧ ConnectedSpace D ∧ ⁅D,D⁆ = D := by
  rw [derived_eq_closure ρ hc hf.injOn]
  exact ⟨(componentDerived K).isClosed_topologicalClosure,closedDerived_connected,
    derived_perfect ρ hc hf.injOn⟩

theorem algebraic_precision [T2Space K] [DecidableEq α] {v : α → K}
    (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ∃ r m : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ∃ M : ℕ, (M:ℝ) ≤ 5 * m * (-Real.log ε)^Single.exponent ∧
        ∀ b ≥ r, InitialNet D v d b M ε := by
  rw [derived_eq_closure ρ hc hf.injOn]
  exact Single.matrix_precision ρ hc hf hv

end DependentRotations.Mixing.Two
