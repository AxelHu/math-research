module

public import FourReverse.Diagonal

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

def normalize
    (ψ : X) (p : Angle → Perm X) (p0 : p 0 = 1)
    (pa : ∀ t u, p (t+u) = p t * p u)
    (pf : Function.Injective fun t => p t ψ)
    (O : I → G → Perm X)
    (ho : ∀ {i j}, i ≠ j → ∀ a b, Commute (O i a) (O j b))
    (hp : ∀ t i a, Commute (p t) (O i a))
    (hw : ∀ z, joint (fun i => O i (L i z)) ψ = p (s z) ψ) :
    Model L (fun z => s z - s 0) X := by
  let V (i : I) (x : G) := O i x * (O i 0)⁻¹
  refine ⟨ψ,p,p0,pa,pf,V,?_,?_,?_,?_⟩
  · intro i
    simp [V]
  · intro i j h a b
    exact ((ho h _ _).mul_right (ho h _ _).inv_right).mul_left
      ((ho h _ _).mul_right (ho h _ _).inv_right).inv_left
  · intro t i a
    exact (hp t i a).mul_right (hp t i _).inv_right
  intro z
  let v (z : Y) (i : I) := O i (L i z)
  have he (t) (z : Y) : Commute (p t) (joint (v z)) := joint_commute (fun _ => hp t _ _)
  have h0 : (joint (v 0))⁻¹ ψ = p (-s 0) ψ := by
    apply (joint (v 0)).injective
    rw [← Perm.mul_apply, mul_inv_cancel, Model.move (he _ _).symm,
      show joint (v 0) ψ = _ from hw 0, ← Perm.mul_apply, ← pa, neg_add_cancel, p0]
  have hd : (fun i => V i (L i z)) = v z * (v 0)⁻¹ := by
    funext i
    simp [v, V]
  have hg (x y) : Apart (v x) (v y) := fun _ _ h => ho h _ _
  rw [hd, joint_mul (hg z 0).inv_right, joint_inv (hg 0 0),
    Perm.mul_apply, h0, Model.move (he _ _).symm,
    show joint (v z) ψ = _ from hw z, ← Perm.mul_apply, ← pa, sub_eq_add_neg, add_comm]

end FourReverse
