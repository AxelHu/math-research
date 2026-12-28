module
public import CommutingLifts.CollisionsInsert

/-!
# Block decomposition of the entire filtration on words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge Filtered

variable {g} (D : g.Setting s) (π : Part s)

omit [Fintype T] [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem regular_restrict {u : T → K} (hu : RegularAt D u π) :
    RegularAt (restrict p D) (u ∘ Subtype.val) π :=
  fun e he => hu (forget e) he

theorem together_faithful (hc : Function.Injective D.c) {u : T → K}
    (hu : RegularAt D u π) :
    Function.Injective (together p D π u L).mulVec :=
  cross_injective p
    (inject_scalar _ (Stock.all _ L) (inj p D hc) (regular_restrict p D π hu))
    (inject_scalar _ (Stock.all _ L) (inj (Outside p) D hc) (regular_restrict (Outside p) D π hu))

def indicesLE (hp : Preserves p (Setoid.comap D.c π)) (n : ℕ) (L : Type*) [LinearOrder L] :
    {i : Index g L // weight D π i ≤ n} ≃
    {z : Index (part g p) L × Index (part g (Outside p)) L // costs p D π z ≤ n} :=
  (indices g p L).subtypeEquiv (fun i => by rw [weight_split p D π hp]; rfl)

section
variable {R : Type*} [Field R]

/-- No other restrictions couple the two blocks, including in small degrees.
The proof uses homogeneous products and a degree-preserving bijection of
indices. No tensor-exactness premise is needed. -/
theorem blocks (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) {u : T → R} (hu : RegularAt D u π)
    (n : ℕ) : atMost D π u L n = low (together p D π u L) (costs p D π) n := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (levels_le p D π hc hg hp u n)
  rw [low_rank _ _ (together_faithful p D π hc hu)]
  exact (Fintype.card_congr (indicesLE p D π hp n L)).symm.trans
    (low_rank _ _ (inject_scalar D (Stock.all V L) hc hu) n).symm

end
end Split

end Collisions

end
end CommutingLifts
