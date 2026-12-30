module
public import PriceChain.BoundsPhase

@[expose] public section

/-!
# The exact budgets for one component and a two-component exchange

Each component uses an auxiliary alphabet of dimension at most m.
Existence is stated for the six-readout support with arbitrary phases.
Upper bounds are realized by explicit trace phases. The quantum
reduction to such components is separate from these results.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

universe u v

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def OneWithin (ξ : K) (A B : Series K E) (m : ℕ) : Prop :=
  ∃ (X : Type v) (_ : AddCommGroup X) (_ : Module K X) (_ : FiniteDimensional K X)
    (f : Quadruple X → UnitAddCircle),
    finrank K X ≤ m ∧ Relabel ξ (withAux p A f) (withAux p B f)

def TwoWithin (ξ : K) (A B : Series K E) (m : ℕ) : Prop :=
  ∃ (X : Type v) (_ : AddCommGroup X) (_ : Module K X) (_ : FiniteDimensional K X)
    (f g : Quadruple X → UnitAddCircle),
    finrank K X ≤ m ∧ Relabel ξ (withAux p A f) (withAux p B g) ∧
      Relabel ξ (withAux p A g) (withAux p B f)

omit [Fact p.Prime] [Algebra (ZMod p) K] in
lemma pair_join (A : Series K E) : Equivalent (copies (Fin 2) A) (join A A) := by
  refine ⟨LinearEquiv.finTwoArrow K E,fun j x y => ?_⟩
  rw [copies_apply,Fin.sum_univ_two]
  rfl

omit [Fact p.Prime] [Algebra (ZMod p) K] in
lemma pair_swap (A B : Series K E) : Equivalent (join A B) (join B A) :=
  ⟨LinearEquiv.prodComm K E E,fun j x y => add_comm (B j x.2 y.2) (A j x.1 y.1)⟩

variable [Fintype K] [DecidableEq K] {p} {ξ : K} {n m : ℕ} {ν : K}

theorem one_iff [CharP K 2] (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    OneWithin p ξ (base K n) (twist K n) m ↔ n * (n-1) / 2 ≤ m := by
  constructor
  · rintro ⟨X,a,b,c,f,hx,hr⟩
    exact (fixed_rows ((auxiliary_iff hξ).mp hr)).trans ((stableRows K f).finrank_le.trans hx)
  intro hm
  obtain ⟨F,a,b,c,B,hf,he⟩ := (base_regular K n).fixed_upper
  rw [finrank_pi,Fintype.card_fin] at hf
  exact ⟨F,a,b,c,chainPhase p B,hf.trans hm,he.permute p ξ⟩

theorem two_iff [CharP K 2] (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    TwoWithin p ξ (base K n) (twist K n) m ↔ n-1 ≤ m := by
  constructor
  · rintro ⟨X,a,b,c,f,g,hx,hr,_⟩
    exact (moving_rows ((auxiliary_iff hξ).mp hr)).1.trans
      ((stableRows K f).finrank_le.trans hx)
  intro hm
  obtain ⟨B,hb,hf,hg⟩ := (base_regular K n).moving_upper
  rw [finrank_pi,Fintype.card_fin] at hb
  exact ⟨LinearMap.range (shift K n),inferInstance,inferInstance,inferInstance,
    chainPhase p B,chainPhase p (bump B),hb.trans hm,hf.permute p ξ,hg.permute p ξ⟩

theorem nonsquare_one (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤)
    (hn : 0 < n) (hv : ¬ IsSquare ν) :
    ¬ OneWithin p ξ (base K n) (ν • base K n) m := by
  rintro ⟨X,a,b,c,f,_,hr⟩
  exact nonsquare_rows_fixed hn hv ((auxiliary_iff hξ).mp hr)

theorem nonsquare_two_iff (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤)
    (hn : 0 < n) (hv : ¬ IsSquare ν) :
    TwoWithin p ξ (base K n) (ν • base K n) m ↔ n ≤ m := by
  constructor
  · rintro ⟨X,a,b,c,f,g,hx,hr,_⟩
    exact (nonsquare_rows_moving hn hv ((auxiliary_iff hξ).mp hr)).1.trans
      ((stableRows K f).finrank_le.trans hx)
  intro hm
  have hnz : ν ≠ 0 := fun h => hv (h ▸ IsSquare.zero)
  have he := (pair_join (base K n)).symm.trans
    ((even_scale _ hnz (I := Fin 2) (by simp)).trans (pair_join _))
  refine ⟨Vec K n,inferInstance,inferInstance,inferInstance,chainPhase p (base K n),
    chainPhase p (ν • base K n),?_,he.permute p ξ,(pair_swap _ _).permute p ξ⟩
  rwa [finrank_pi,Fintype.card_fin]

end
end PhasePrices.Chain
