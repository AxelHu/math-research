module

public import OrderedStrategy.Relations

@[expose] public section

/-!
# Reindexing an equal-modulus state

The termwise identity can be evaluated by any function that turns
addition of the phase into scalar multiplication. This isolates the
finite sum calculation from the choice of coefficient ring.
-/

namespace OrderedPhases.Strategy

open Finset

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]

theorem parameter_count (I : Type*) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :
    Fintype.card (Parameter I p) = p^(Fintype.card I+1) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_succ']

theorem support_count (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (p : ℕ) [Fact p.Prime] :
    (univ.image (code : Parameter I p → Label I p)).card = p^(Fintype.card I+1) := by
  rw [card_image_of_injective _ code_injective, card_univ, parameter_count]

/-- For instance, take R to be the complex numbers, V the tensor
coordinate space, and E(t,e) the t-th coordinate vector times the
p²-th root with exponent e. The same common normalization can be
included in E. -/
theorem Realizes.state_sum {D X R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {L : I × ZMod p → X → D} {q : X → ZMod p} (h : Realizes L q)
    (E : Label I p × ZMod (p^2) → V) (χ : ZMod p → R)
    (he : ∀ t e c, E (t,e+scale p c) = χ c • E (t,e)) :
    ∃ u v : I × ZMod p → D → ZMod p, ∀ x,
      (∑ b, E (joint (fun j => u j (L j x)) (fun j => v j (L j x)) (stateTerm b))) =
        χ (q x) • ∑ b : Parameter I p, E (stateTerm b) := by
  obtain ⟨_,_,u,v,σ,hσ⟩ := h
  refine ⟨u,v,fun x => ?_⟩
  rw [smul_sum]
  refine Fintype.sum_equiv (σ x) _ _ fun b => ?_
  rw [hσ x b]
  exact he _ _ _

end OrderedPhases.Strategy
