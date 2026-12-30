module
public import PriceChain.Affine
public import PriceChain.Powers

@[expose] public section

/-!
# Phase equivalence and simultaneous congruence

This equivalence uses actual circle-valued functions. It includes
translations and arbitrary phase corrections along the six readouts.
Repeated phases are evaluated on the product alphabet.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [Fintype I]

def PhaseMatch (ξ : K) (f : Quadruple X → UnitAddCircle)
    (g : Quadruple E → UnitAddCircle) : Prop :=
  ∃ (e : X ≃ₗ[K] E) (t : Quadruple E),
    Polar.Local (six ξ) (fun w => g (simultaneous e w + t) - f w)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {ξ : K}
    {A : Series K X} {B : Series K E} {f : Quadruple X → UnitAddCircle}

lemma PhaseMatch.rectangle (h : PhaseMatch ξ f (chainPhase p B)) :
    ∃ e : X ≃ₗ[K] E, ∀ (x y : X) (j : Bool),
      ZMod.toAddCircle (Algebra.trace (ZMod p) K (B (if j then 1 else 0) (e x) (e y))) =
        Chain.rectangle f (leftSlot x) (rightSlot j y) 0 := by
  obtain ⟨e,t,he⟩ := h
  refine ⟨e,fun x y j => ?_⟩
  have h0 := local_rectangle he (disjoint_slots ξ j x y) 0
  rw [simultaneous_rectangle,rectangle_chain] at h0
  exact sub_eq_zero.mp h0

lemma phase_join (A : Series K X) (B : Series K E) (w : Quadruple (X × E)) :
    chainPhase p (join A B) w =
      chainPhase p A (fun i => (w i).1) + chainPhase p B (fun i => (w i).2) := by
  simp only [chainPhase,join,block_apply,map_add]
  abel

lemma phase_copies (A : Series K X) (w : Quadruple (I → X)) :
    chainPhase p (copies I A) w = ∑ i, chainPhase p A (fun j => w j i) := by
  simp only [chainPhase,copies_apply,← sum_add_distrib,map_sum]

variable [Fintype K] [DecidableEq K]

lemma separate {x y : K} (h : ∀ a : K, Algebra.trace (ZMod p) K (a*x) =
    Algebra.trace (ZMod p) K (a*y)) : x = y := by
  apply neg_injective
  rw [← trace_average (ZMod p),← trace_average (ZMod p)]
  simp only [h]

theorem phase_iff :
    PhaseMatch ξ (chainPhase p A) (chainPhase p B) ↔
    Congruent (A 0) (A 1) (B 0) (B 1) := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := h.rectangle p
    have hh (j : Bool) (x y : X) :
        B (if j then 1 else 0) (e x) (e y) = A (if j then 1 else 0) x y := by
      apply separate p
      intro a
      have hr := he (a • x) y j
      rw [rectangle_chain,map_smul,map_smul,map_smul,LinearMap.smul_apply,
        LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hr
      exact ZMod.toAddCircle_injective p hr
    exact ⟨e,hh false,hh true⟩
  rintro ⟨e,h0,h1⟩
  refine ⟨e,0,?_⟩
  have hu (w : Quadruple X) (i : Fin 4) : simultaneous e w i = e (w i) := rfl
  simp only [add_zero,chainPhase,hu,h0,h1,sub_self]
  exact Polar.Local.const (0 : UnitAddCircle)

variable {n : ℕ} {ν : K}

theorem no_phase_power [CharP K 2] [Nonempty I] (hn : 2 ≤ n) :
    ¬ PhaseMatch ξ (chainPhase p (copies I (base K n)))
      (chainPhase p (copies I (twist K n))) :=
  fun h => no_power hn ((phase_iff p).mp h)

theorem phase_power_iff_even (hn : 0 < n) (hv : ¬ IsSquare ν) :
    PhaseMatch ξ (chainPhase p (copies I (base K n)))
      (chainPhase p (copies I (ν • base K n))) ↔ Even (Fintype.card I) :=
  (phase_iff p).trans (power_iff_even hn hv)

end
end PhasePrices.Chain
