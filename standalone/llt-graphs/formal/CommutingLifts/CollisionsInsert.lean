module
public import CommutingLifts.CollisionsProducts

/-!
# Inclusion of the block product generators with their exact degrees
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

-- Use the same equality on positions when the grid is a subtuple as
-- when it is the input to the general theorem.
local instance (priority := high) regionEq {U : Type*} [LinearOrder U] {a : U → Prop} :
    DecidableEq (Subtype a) := LinearOrder.toDecidableEq

open Bridge Filtered
variable {g} (D : g.Setting s) (π : Part s)

theorem gen_eval (u : T → K) (i : Index (part g p) L) (j : Index (part g (Outside p)) L) :
    (together p D π u L).col (i,j) = eval u ∘
      external g p ((frame (restrict p D) (Stock.all _ L) K π).col i)
        ((frame (restrict (Outside p) D) (Stock.all _ L) K π).col j) := by
  rw [external_eval]
  funext w
  simp only [together,mat,Bridge.scalar,crossed,col_apply,of_apply,Matrix.map_apply,times,Function.comp_apply]

theorem gen_mem (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) (i : Index (part g p) L)
    (j : Index (part g (Outside p)) L) :
    external g p ((frame (restrict p D) (Stock.all _ L) K π).col i)
        ((frame (restrict (Outside p) D) (Stock.all _ L) K π).col j) ∈
      space D (Stock.all _ L) K π := by
  apply external_mem p D π hc hg hp
  · exact each_column _ _
  · exact each_column _ _

theorem gen_low (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) (u : T → K) (i : Index (part g p) L)
    (j : Index (part g (Outside p)) L) :
    (together p D π u L).col (i,j) ∈ atMost D π u L (costs p D π (i,j)) := by
  rw [gen_eval]
  exact evaluate D (Stock.all V L) hc π u (gen_mem p D π (K := K) hc hg hp i j)
    (external_degree p D π (K := K) hc i j)

theorem levels_le (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) (u : T → K) (n : ℕ) :
    low (together p D π u L) (costs p D π) n ≤ atMost D π u L n := by
  apply (low_le (together p D π u L) (costs p D π) n (atMost D π u L n)).mpr
  rintro ⟨i,j⟩ hij
  apply low_mono (mat D π u L) (weight D π) hij
  exact gen_low p D π hc hg hp u i j

end Split

end Collisions

end
end CommutingLifts
