module

public import PriceAtoms.Overlap

/-!
# Finite product-vector expansions

A price-free sufficient hypothesis for coverage: each input admits
an iterated compatible sum of positive multiples of local contractions
of the unit. Complex scalar phases can be absorbed into the contraction.
-/

@[expose] public section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T]

inductive UnitExpansion (S : Model T) : T → Prop
  | term {x : T} (h : S.step 1 x) (r : ℝ) : UnitExpansion S (S.scale r x)
  | sum {x y z : T} (h : S.sum x y z) :
      UnitExpansion S x → UnitExpansion S y → UnitExpansion S z

variable {S : Model T} {M : Submonoid T} {f : M → ℝ}

theorem UnitExpansion.cert {x : T} (h : UnitExpansion S x) (f : M → ℝ) :
    ∃ a, Cert S M f x a := by
  induction h with
  | term hp r =>
    have h1 : Cert S M f 1 (exp (f 1)) := .atom 1
    exact ⟨_,.scale r (.step hp h1)⟩
  | sum hs _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a+b,.sum hs ha hb⟩

theorem AtomicCover.of_expansion (h : ∀ x, UnitExpansion S x) (f : M → ℝ) :
    AtomicCover S M f :=
  fun x => (h x).cert f

theorem AtomicCover.reprice (h : AtomicCover S M f) (g : M → ℝ) :
    AtomicCover S M g := by
  intro x
  obtain ⟨a,hx⟩ := h x
  induction hx with
  | atom u => exact ⟨_,.atom u⟩
  | step hs _ ih =>
    obtain ⟨_,hc⟩ := ih
    exact ⟨_,.step hs hc⟩
  | scale r _ ih =>
    obtain ⟨_,hc⟩ := ih
    exact ⟨_,.scale r hc⟩
  | unscale r _ ih =>
    obtain ⟨_,hc⟩ := ih
    exact ⟨_,.unscale r hc⟩
  | sum hs _ _ ih ik =>
    obtain ⟨_,ha⟩ := ih
    obtain ⟨_,hb⟩ := ik
    exact ⟨_,.sum hs ha hb⟩

theorem exists_gauge_of_expansion {L : M → T → ℝ} (hf : AdditivePrice f)
    (h : ∀ x, UnitExpansion S x) (hs : AtomSupport S M L) (hc : AtomComparison f L) :
    ∃ g : T → ℝ, Gauge S g ∧ ∀ u : M, g u = f u :=
  exists_atomicGauge hf (.of_expansion h f) hs hc

end PhasePrices
