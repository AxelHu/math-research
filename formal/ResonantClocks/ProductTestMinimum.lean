import ResonantClocks.ClassFormula

/-! Restate minima over the original tuples of invariant class subspaces. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {J : Type*} [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j))

variable [Fintype J]

def classMinimum (c : ∀ j, Submodule ℝ (Y j) → ℝ)
    (r : Submodule ℝ (∀ j, Y j) → ℕ) (d : ℝ) : Prop :=
  (∃ U, invariant H U ∧ (r (Submodule.pi Set.univ U) : ℝ) + (∑ j, c j (U j)) = d) ∧
    ∀ V, invariant H V → d ≤ (r (Submodule.pi Set.univ V) : ℝ) + ∑ j, c j (V j)

theorem product_minimum (c : ∀ j, Submodule ℝ (Y j) → ℝ)
    (r : Submodule ℝ (∀ j, Y j) → ℕ) (d : ℝ) :
    attains (operators H) (fun V => (r V : ℝ) + sumPrice c V) d ↔ classMinimum H c r d := by
  constructor
  · rintro ⟨⟨U,hU,he⟩,hl⟩
    obtain ⟨V,hV,rfl⟩ := (stable_iff H U).mp hU
    refine ⟨⟨V,hV,?_⟩,?_⟩
    · simpa only [sumPrice,factor_pi] using he
    · intro W hW
      simpa only [sumPrice,factor_pi] using hl _ (pi_stable H hW)
  · rintro ⟨⟨V,hV,he⟩,hl⟩
    refine ⟨⟨_,pi_stable H hV,?_⟩,?_⟩
    · simpa only [sumPrice,factor_pi] using he
    · intro U hU
      obtain ⟨W,hW,rfl⟩ := (stable_iff H U).mp hU
      simpa only [sumPrice,factor_pi] using hl W hW

end ResonantClocks.LabelTests
