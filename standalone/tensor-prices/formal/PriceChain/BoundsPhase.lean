module
public import PriceChain.Support
public import PriceChain.Restrict
public import PriceChain.Upper

@[expose] public section

/-!
# Dimensions for arbitrary auxiliary phases on the same support

Auxiliary phases may be arbitrary circle-valued functions. The
hypothesis consists only of readout symbol permutations and local
phase corrections. The lower bounds hold on stable rows and hence
also on the entire alphabet.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K Y]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {ξ : K} {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}
    {n : ℕ} {ν : K}

theorem fixed_rows [CharP K 2]
    (h : AffineMatch p ξ (base K n) (twist K n) f f) :
    n * (n-1) / 2 ≤ finrank K (stableRows K f) := by
  obtain ⟨c,d,hc⟩ := capture_rows p K f
  exact trace_fixed (h.rows hc hc)

theorem moving_rows [CharP K 2]
    (h : AffineMatch p ξ (base K n) (twist K n) f g) :
    n-1 ≤ finrank K (stableRows K f) ∧ n-1 ≤ finrank K (stableRows K g) := by
  obtain ⟨c,d,hc⟩ := capture_rows p K f
  obtain ⟨r,s,hr⟩ := capture_rows p K g
  exact trace_moving (h.rows hc hr)

theorem nonsquare_rows_fixed (hn : 0 < n) (hv : ¬ IsSquare ν) :
    ¬ AffineMatch p ξ (base K n) (ν • base K n) f f := by
  obtain ⟨c,d,hc⟩ := capture_rows p K f
  exact fun h => trace_nonsquare_fixed hn hv (h.rows hc hc)

theorem nonsquare_rows_moving (hn : 0 < n) (hv : ¬ IsSquare ν)
    (h : AffineMatch p ξ (base K n) (ν • base K n) f g) :
    n ≤ finrank K (stableRows K f) ∧ n ≤ finrank K (stableRows K g) := by
  obtain ⟨c,d,hc⟩ := capture_rows p K f
  obtain ⟨r,s,hr⟩ := capture_rows p K g
  exact trace_nonsquare_moving hn hv (h.rows hc hr)

section
variable {E : Type*} [AddCommGroup E] [Module K E] {A B : Series K E}
    {C : Series K X} {D : Series K Y}

omit [Fintype K] [DecidableEq K] [FiniteDimensional K X] [FiniteDimensional K Y] in
lemma auxiliary_iff (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    Relabel ξ (withAux p A f) (withAux p B g) ↔ AffineMatch p ξ A B f g :=
  relabel_iff hξ

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
lemma Equivalent.permute (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (h : Equivalent (join A C) (join B D)) (ξ : K) :
    Relabel ξ (withAux p A (chainPhase p C)) (withAux p B (chainPhase p D)) := by
  have ha : chainPhase p (join A C) = withAux p A (chainPhase p C) := funext (phase_join p A C)
  have hb : chainPhase p (join B D) = withAux p B (chainPhase p D) := funext (phase_join p B D)
  rw [← ha,← hb]
  exact PhaseMatch.relabel ((phase_iff p).mpr h.pair)

end

end
end PhasePrices.Chain
