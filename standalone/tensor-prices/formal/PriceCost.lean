module

public import PriceCost.Infimum

/-!
# Single-source cost and its slice dual

A finite expansion of every target and one normalized slice suffice
to construct the logarithmic one-shot cost. For each source the cost
itself, normalized at the unit, is a single slice attaining all target
gaps simultaneously.
-/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T] {S : Model T} {c : T → T → ℝ}

theorem singleCost_cost (hu : ∀ x, UnitExpansion S x) (hs : ∃ g, Slice S g) :
    Cost S (singleCost S) :=
  Ticket.cost_of_isGLB (singleCost_isGLB hu hs)

/-- The infimum formula, cost laws and bound for every slice, together. -/
theorem singleCost_spec (hu : ∀ x, UnitExpansion S x) (hs : ∃ g, Slice S g) :
    (∀ a b, IsGLB {r : ℝ | Ticket S a b r} (exp (singleCost S a b))) ∧
    Cost S (singleCost S) ∧
    ∀ f, Slice S f → ∀ x y, f y - f x ≤ singleCost S x y :=
  ⟨singleCost_isGLB hu hs,singleCost_cost hu hs,fun _ hf => hf.le_singleCost hu⟩

/-- Normalizing one source row gives a slice without any multiplicativity
requirement on its values at different targets. -/
theorem Cost.rowSlice (hc : Cost S c) (a : T) :
    Slice S (fun x => c a x - c a 1) where
  unit := sub_self _
  mono he := sub_le_sub (hc.mono a he) le_rfl
  scale r x := by rw [hc.scale,add_sub_assoc]
  tri he := by
    rw [exp_sub,exp_sub,exp_sub,← add_div]
    exact div_le_div_of_nonneg_right (hc.tri a he) (exp_pos _).le

theorem Cost.row_gap (hc : Cost S c) (x y : T) :
    (c x y - c x 1) - (c x x - c x 1) = c x y := by
  rw [sub_sub_sub_cancel_right,hc.self,sub_zero]

/-- Every real-valued cost satisfying the model laws is bounded by the
one obtained from finite tickets. Its own row supplies the testing slice. -/
theorem Cost.le_singleCost (hc : Cost S c) (hu : ∀ x, UnitExpansion S x) :
    c ≤ singleCost S := by
  intro x y
  have he := (hc.rowSlice x).le_singleCost hu x y
  rw [hc.row_gap] at he
  exact he

/-- Exact one-shot duality. Attainment is on the slice side only. -/
theorem singleCost_isGreatest (hu : ∀ x, UnitExpansion S x) (hs : ∃ g, Slice S g)
    (x y : T) :
    IsGreatest {r : ℝ | ∃ f, Slice S f ∧ r = f y - f x} (singleCost S x y) := by
  have hc := singleCost_cost hu hs
  refine ⟨⟨_,hc.rowSlice x,(hc.row_gap x y).symm⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact hf.le_singleCost hu x y

end PhasePrices
