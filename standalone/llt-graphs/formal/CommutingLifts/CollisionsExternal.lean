module
public import CommutingLifts.CollisionsProjection
public import CommutingLifts.CollisionsDivide

/-!
# External products in the actual shifted images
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


open Bridge

def external (f : Word (g.Region p) L → MvPolynomial (Subtype p) K)
    (k : Word (g.Region (Outside p)) L → MvPolynomial (Subtype (Outside p)) K)
    (w : Word V L) := inc (f (cut g p w)) * inc (k (cut g (Outside p) w))

def times {R : Type*} [Mul R] (f : Word (g.Region p) L → R)
    (k : Word (g.Region (Outside p)) L → R)
    (w : Word V L) := f (cut g p w) * k (cut g (Outside p) w)

variable {g} (D : g.Setting s) (π : Part s)

/-- The external product uses the actual coordinates of the word rows.
Normalizing after the product agrees with normalizing on both sides. -/
theorem external_mem (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π))
    {f : Word (g.Region p) L → MvPolynomial (Subtype p) K}
    {k : Word (g.Region (Outside p)) L → MvPolynomial (Subtype (Outside p)) K}
    (hf : f ∈ space (restrict p D) (Stock.all _ _) K π)
    (hk : k ∈ space (restrict (Outside p) D) (Stock.all _ _) K π) :
    external g p f k ∈ space D (Stock.all _ _) K π := by
  rw [member _ _ (inj p D hc),Grid.Setting.image_iff _ _ _ (part_onto g p hg)] at hf
  rw [member _ _ (inj _ D hc),Grid.Setting.image_iff _ _ _ (part_onto g (Outside p) hg)] at hk
  rw [member _ _ hc,D.image_iff _ _ hg]
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hy,hk⟩ := hk
  refine ⟨glue g p x y,spline g p _ hp hx hy,?_⟩
  funext w
  rw [project g p x y ((part g p).forget _ bot_le hx)
      ((part g (Outside p)).forget _ bot_le hy),hf,hk,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul,mul_mul_mul_comm,scale_split p D π hp]
  rfl

omit [Fintype V] [Fintype C] [Fintype T] [Fintype L] [LinearOrder L]
    [IsDomain K] [UniqueFactorizationMonoid K] in
theorem external_eval (u : T → K)
    (f : Word (g.Region p) L → MvPolynomial (Subtype p) K)
    (k : Word (g.Region (Outside p)) L → MvPolynomial (Subtype (Outside p)) K) :
    eval u ∘ external g p f k = times g p (eval (u ∘ Subtype.val) ∘ f)
      (eval (u ∘ Subtype.val) ∘ k) := by
  funext w
  simp only [Function.comp_apply,external,times,map_mul,inc,eval_rename]

end Split

end Collisions

end
end CommutingLifts
