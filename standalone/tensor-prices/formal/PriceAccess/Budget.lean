module

public import PriceAccess.Envelope
public import PriceGeo.Inventory

/-! A price realizing one-sided budgets with arbitrary phased input lists. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace OneSided

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {A : Type*} [CommMonoid A] {v : A →* T} {a : A → ℝ}
variable {M : Submonoid T} {w : M → ℝ} {L : M → T → ℝ}

open Geometry
variable {G : Type*} [AddCommGroup G]

/-- For a route from (i,y) to u of cost b at scale λ and overlap α, the
claim has left side the change of inventory, and right side equal to
b/λ - log α + input budget - target baseline. Additional inequalities
can be included in the same E. -/
structure Offers (E : Set (G × ℝ)) (v : A →* T) (a : A → ℝ) (w : M → ℝ)
    (L : M → T → ℝ) (r : A → G) (s : M → G) : Prop where
  source_add : AdditivePrice a
  target_add : AdditivePrice w
  source_record (i j : A) : r (i*j) = r i + r j
  target_record (u y : M) : s (u*y) = s u + s y
  full (x : G) : ∃ z, (x,z) ∈ E
  support (u y : M) (i : A) (t : ℝ) :
    (∀ c, (s u - (r i + s y),c + (a i + w y) - w u) ∈ E → exp (-c) ≤ t) →
    L u (v i * y) ≤ t

theorem Offers.realize {E : Set (G × ℝ)} {r : A → G} {s : M → G}
    (ho : Offers E v a w L r s) (hb : Balanced E)
    (hs : AtomSupport S M L) (he : ∀ x, UnitExpansion S x) :
    ∃ (f : T → ℝ) (h : G →+ ℝ), Price S f ∧
      (∀ g c, (g,c) ∈ E → h g ≤ c) ∧
      (∀ u : M, f u = w u + h (s u)) ∧ (∀ i, f (v i) ≤ a i + h (r i)) := by
  obtain ⟨h,hh⟩ := hb.extend ho.full
  let a' : A → ℝ := fun i => a i + h (r i)
  let w' : M → ℝ := fun u => w u + h (s u)
  have ha : AdditivePrice a' := by
    intro i j
    unfold a'
    rw [ho.source_add,ho.source_record,map_add,add_add_add_comm]
  have hw : AdditivePrice w' := by
    intro u y
    unfold w'
    rw [ho.target_add,ho.target_record,map_add,add_add_add_comm]
  have hc : Comparison v a' w' L := by
    intro u y i
    apply ho.support
    intro c hr
    apply exp_le_exp.mpr
    have hbound := hh _ _ hr
    rw [map_sub,map_add] at hbound
    unfold a' w'
    linarith
  obtain ⟨f,hf,hw',ha'⟩ := hc.extend hw ha hs he
  exact ⟨f,h,hf,hh,hw',ha'⟩

end OneSided
end PhasePrices
