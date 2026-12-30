module

public import PriceGeo.Inventory

/-! From tests on balanced products to one global multiplicative price. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry

variable {T R G : Type*} [CommMonoid T] [CommMonoid R] [AddCommGroup G]
    {M : Submonoid T} {S : Model T} {L : M → T → ℝ}
    {j : R →* M} {w : R → G} {ar : R → R → ℝ → Prop}


/-- R records factorizations. Distinct records may represent the same tensor.
    The charge c is measured in log-norm units. An overlap a after transport
    cost b at scale λ has charge b/λ - log a. -/
structure Routes (L : M → T → ℝ) (j : R →* M) (w : R → G)
    (ar : R → R → ℝ → Prop) : Prop where
  record (x y : R) : w (x*y) = w x + w y
  surj : Function.Surjective j
  parallel {x y u v : R} {c d : ℝ} :
    ar x y c → ar u v d → ar (x*u) (y*v) (c+d)
  access (g : G) : ∃ x y c, w y - w x = g ∧ ar x y c
  trivial {x y : R} : j x = j y → ar x y 0
  support (x y : R) (a : ℝ) : (∀ c, ar x y c → exp (-c) ≤ a) → L (j y) (j x) ≤ a

namespace Routes

/-- The baseline price p is fixed up to the addition of a linear function
of the inventory w. All named configurations may be imposed at once. -/
def claims (w : R → G) (ar : R → R → ℝ → Prop) (p : R → ℝ) : Set (G × ℝ) :=
  {z | ∃ x y c, ar x y c ∧ z.1 = w y - w x ∧ z.2 = c + p x - p y}

variable {p : R → ℝ} (h : Routes L j w ar)
include h

theorem price_inventory (hp : AdditivePrice p)
    (hb : ∀ x y c, w x = w y → ar x y c → p y - p x ≤ c) :
    ∃ f : G →+ ℝ, ∀ x y c, ar x y c →
      (p y + f (w y)) - (p x + f (w x)) ≤ c := by
  have bd : Balanced (claims w ar p) := by
    constructor
    · exact ⟨1,1,0,h.trivial rfl,(sub_self _).symm,by simp⟩
    · rintro a b c d ⟨x,y,t,h₁,hx,hy⟩ ⟨u,v,s,h₂,hu,hv⟩
      change a = _ at hx
      change b = _ at hu
      change c = _ at hy
      change d = _ at hv
      refine ⟨x*u,y*v,t+s,h.parallel h₁ h₂,?_,?_⟩
      · change a+b = _
        rw [hx,hu,h.record,h.record,add_sub_add_comm]
      · change c+d = _
        rw [hy,hv,hp _ _, hp _ _]
        ring
    · rintro u ⟨x,y,c,ha,he,hu⟩
      change 0 = w y - w x at he
      change u = _ at hu
      linarith [hb x y c (sub_eq_zero.mp he.symm).symm ha]
  have accessible (g : G) : ∃ r, (g,r) ∈ claims w ar p := by
    obtain ⟨x,y,c,he,ha⟩ := h.access g
    exact ⟨_,x,y,c,ha,he.symm,rfl⟩
  obtain ⟨f,hf⟩ := bd.extend accessible
  refine ⟨f,fun x y c ha => ?_⟩
  have hi := hf _ _ ⟨x,y,c,ha,rfl,rfl⟩
  rw [map_sub] at hi
  linarith

/-- Identifying records of the same tensor is a consequence of the zero
route. No independence of the generators in the tensor monoid is assumed. -/
theorem realize (hs : AtomSupport S M L) (he : ∀ x, UnitExpansion S x)
    (hp : AdditivePrice p)
    (hb : ∀ x y c, w x = w y → ar x y c → p y - p x ≤ c) :
    ∃ (F : T → ℝ) (f : G →+ ℝ), Price S F ∧ ∀ x, F (j x) = p x + f (w x) := by
  obtain ⟨f,hf⟩ := h.price_inventory hp hb
  choose r hr using h.surj
  let a : M → ℝ := fun z => p (r z) + f (w (r z))
  have eq (x : R) : a (j x) = p x + f (w x) := by
    exact le_antisymm (sub_nonpos.mp (hf _ _ _ (h.trivial (hr (j x)).symm)))
      (sub_nonpos.mp (hf _ _ _ (h.trivial (hr (j x)))))
  have add : AdditivePrice a := by
    intro u v
    have hh : j (r u * r v) = u*v := by rw [map_mul,hr,hr]
    rw [← hh, eq, hp _ _, h.record, map_add]
    unfold a
    ring
  have cmp : AtomComparison a L := by
    intro u v
    have hh := h.support (r v) (r u) (exp (a v - a u))
    rw [hr,hr] at hh
    apply hh
    intro c hc
    apply exp_le_exp.mpr
    unfold a
    linarith [hf _ _ _ hc]
  obtain ⟨b,hg,ha⟩ := exists_gauge_of_expansion add he hs cmp
  obtain ⟨F,_,hF,hA⟩ := hg.extends_price add ha
  exact ⟨F,f,hF,fun x => (hA _).trans (eq x)⟩

end Routes

end Geometry
end PhasePrices
