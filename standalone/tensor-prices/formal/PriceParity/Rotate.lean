module
public import PriceParity.OddMatch

@[expose] public section

/-!
# Orthogonal doubling by two commuting operators

A symmetric transfer acts self-adjointly under every integral
polynomial in the operator. A sum of two commuting squares is the
Gram operator of a rotation on two copies.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {A B T : End K X}

lemma Quadratic.all_small (hf : Quadratic L f) (T : End K X) : Small L f T :=
  hf.comp T

lemma Quadratic.generated (hf : Quadratic L f) (ht : Transfer L f f T T)
    (ha : A ∈ Subring.closure ({T} : Set (End K X))) : Transfer L f f A A := by
  induction ha using Subring.closure_induction with
  | mem a ha => exact (Set.mem_singleton_iff.mp ha).symm ▸ ht
  | zero =>
    constructor
    intro W _ _ x y
    rw [post_zero,post_zero,polar_zero,polar_zero_right]
  | one => exact ⟨fun _ _ => rfl⟩
  | add a b _ _ ha hb => exact ha.add hb (hf.all_small _) (hf.all_small _)
  | neg a _ ha => exact ha.neg (hf.all_small _) (hf.all_small _)
  | mul a b hx hy ha hb =>
    have he : b*a = a*b := (generated_commute hy hx).eq
    have hh : Transfer L f f (a*b) (b*a) := hb.comp ha
    rwa [he] at hh

def rotate (A B : End K X) : End K (X × X) where
  toFun z := (A z.1 - B z.2,B z.1 + A z.2)
  map_add' _ _ := by ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> abel
  map_smul' _ _ := by ext <;> simp [smul_add,smul_sub]

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma rotate_inverse (hc : Commute A B) (z : X × X) :
    rotate A (-B) (rotate A B z) = ((A^2+B^2) z.1,(A^2+B^2) z.2) := by
  have hh (x : X) : A (B x) = B (A x) := LinearMap.congr_fun hc.eq x
  apply Prod.ext <;>
    simp only [rotate,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,LinearMap.neg_apply,
      LinearMap.add_apply,sq,mul_apply_eq_comp,hh] <;> abel

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma rotate_bijective [Finite X] (hc : Commute A B) (h : IsUnit (A^2+B^2)) :
    Function.Bijective (rotate A B) := by
  apply Finite.injective_iff_bijective.mp
  intro u v he
  have hh := congrArg (rotate A (-B)) he
  rw [rotate_inverse hc,rotate_inverse hc] at hh
  have hi := ((End.isUnit_iff _).mp h).1
  exact Prod.ext (hi (congrArg Prod.fst hh)) (hi (congrArg Prod.snd hh))

lemma polar_rotation (hf : Quadratic L f)
    (ha : Transfer L f f A A) (hb : Transfer L f f B B) (hc : Commute A B)
    (u v : Route L U (X × X)) :
    polar (together f f) (post (rotate A B) u) (post (rotate A B) v) =
      polar f (fst u) (post (A^2+B^2) (fst v)) +
      polar f (snd u) (post (A^2+B^2) (snd v)) := by
  let a := fst u
  let b := snd u
  let c := fst v
  let d := snd v
  rw [polar_together]
  change polar f (post A a - post B b) (post A c - post B d) +
    polar f (post B a + post A b) (post B c + post A d) = _
  have hx (x y : Route L U X) : polar f x (-y) = -polar f x y := by
    rw [polar_symm,(hf.central y).neg_pair,polar_symm]
  have hy (x y z : Route L U X) : polar f (x+y) z = polar f x z + polar f y z :=
    hf.central y x z
  simp only [sub_eq_add_neg,hy,Central.split (hf.central _),hx,
    Central.neg_pair (hf.central _),ha.act,hb.act,← post_mul,hc.eq,sq,post_add]
  abel


end
end PhasePrices.Parity
