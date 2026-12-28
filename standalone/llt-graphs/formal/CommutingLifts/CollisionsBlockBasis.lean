module
public import CommutingLifts.CollisionsBlock
public import CommutingLifts.CollisionsSame

/-!
# Product bases before any specialization or reduction to a line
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


open Bridge
variable {g} (D : g.Setting s) (π : Part s)
variable {R : Type*} [Field R]

/-- One product column for each unrestricted legal filling. -/
def tensor (R : Type*) [Field R] (L : Type*) [LinearOrder L] [Fintype L] :
    Matrix (Word V L) (Index g L) (MvPolynomial T R) :=
  Matrix.of fun w i => external g p
    ((frame (restrict p D) (Stock.all _ L) R π).col (sideIndex g p i))
    ((frame (restrict (Outside p) D) (Stock.all _ L) R π).col (sideIndex g (Outside p) i)) w

theorem tensor_eval (u : T → R) :
    (tensor p D π R L).map (eval u) =
      (together p D π u L).submatrix id (indices g p L) := by
  apply Matrix.ext
  intro w i
  exact (congrFun (gen_eval p D π u (sideIndex g p i) (sideIndex g (Outside p) i)) w).symm

theorem tensor_inj (hc : Function.Injective D.c) {u : T → R} (hu : RegularAt D u π) :
    Function.Injective ((tensor p D π R L).map (eval u)).mulVec := by
  intro x y h
  rw [tensor_eval,submatrix_mulVec_equiv,submatrix_mulVec_equiv] at h
  have hh := together_faithful p D π (L := L) hc hu h
  funext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    congrFun hh (indices g p L i)

/-- Polynomial reconstruction in the original row coordinates, before
restriction to a line or specialization of the colors. -/
theorem tensor_image (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) {u : T → R} (hu : RegularAt D u π) :
    (tensor p D π R L).mulVecLin.range = space D (Stock.all V L) R π := by
  refine Homogeneous.same_frame (weight D π) (frame D (Stock.all V L) R π) _
    (faithful D _ hc π) ?_ (homogeneous D _ hc π) ?_ u (tensor_inj p D π hc hu)
  · intro i
    exact gen_mem p D π (K := R) hc hg hp (sideIndex g p i) (sideIndex g (Outside p) i)
  · intro w i
    rw [zero_add,weight_split p D π hp]
    exact external_degree p D π (K := R) hc (sideIndex g p i) (sideIndex g (Outside p) i) w

end Split

end Collisions

end
end CommutingLifts
