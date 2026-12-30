module
public import PriceParity.Plane

@[expose] public section

/-!
# Hyperbolic absorption in a nonlinear background

Norm inclusion gives a concrete witness for the identity of a
quadratic factor. The resulting shear acts on three sets of actual
letters and preserves the nonlinear part of the background.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {b : Phase I Y} {C : X →ₗ[K] Y} {D : Y →ₗ[K] X} {F R : End K X}

def absorb (C : X →ₗ[K] Y) (D : Y →ₗ[K] X) (F : End K X) : Triple X Y ≃ₗ[K] Triple X Y where
  toFun v := ((v.1.1,v.1.2 + (D v.2 + F v.1.1)),v.2 + C v.1.1)
  invFun v := ((v.1.1,v.1.2 - (D (v.2 - C v.1.1) + F v.1.1)),v.2 - C v.1.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> abel
  map_smul' c v := by ext <;> simp [smul_add]

variable [CharP K 2]

lemma Represents.plane_cross (h : Represents L f b 1 C D F R)
    (x y : Route L U X) (t s : Route L U Y) :
    polar f (post D t + post F x) y + polar f x (post D s + post F y) +
      polar b (t + post C x) (s + post C y) = polar f x y + polar b t s := by
  simpa only [change,post_one,map_zero,zero_add,polar_zero,polar_zero_right]
    using h.cross 0 0 x y t s

lemma absorbed_polar (hf : Quadratic L f) (h : Represents L f b 1 C D F R)
    (x y : Route L U (Triple X Y)) :
    polar (doubled f b) (post (triangle K X Y).toLinearMap x)
      (post (triangle K X Y).toLinearMap y) =
    polar (together (plane f) b) (post (absorb C D F).toLinearMap x)
      (post (absorb C D F).toLinearMap y) := by
  rw [triangular_polar hf,polar_together,hf.plane_formula,hf.plane_formula]
  let a := fst (fst x)
  let v := snd (fst x)
  let r := snd x
  let d := fst (fst y)
  let w := snd (fst y)
  let s := snd y
  change polar f a d + (polar f a w + polar f v d) + polar b r s =
    polar f a (w + (post D s + post F d)) +
      polar f (v + (post D r + post F a)) d +
        polar b (r + post C a) (s + post C d)
  rw [(hf.central a).split,(hf.central d).split_left]
  calc
    _ = (polar f a w + polar f v d) + (polar f a d + polar b r s) := by abel
    _ = _ := by rw [← h.plane_cross a d r s]; abel

omit [CharP K 2] in
lemma Quadratic.self (hf : Quadratic L f) : InNorm L f f 1 := by
  have ht : Transfer L f f (1 : End K X) 1 := ⟨fun _ _ => rfl⟩
  exact ⟨1,1,0,0,Represents.one ht hf hf⟩

theorem absorption [FiniteDimensional K X] [FiniteDimensional K Y] (hd : ScalarDetection L)
    (hf : Quadratic L f) (hc : Covered L f b) :
    AffineEq L (doubled f b) (together (plane f) b) := by
  obtain ⟨C,D,F,R,h⟩ := hc.act f 1 hf.self
  let e := triangle K X Y
  apply linear_congruence hd (e.symm.trans (absorb C D F))
  intro W _ _ x y
  have hx (x : Route L W (Triple X Y)) :
      post e.toLinearMap (post e.symm.toLinearMap x) = x :=
    Subtype.ext (funext fun w => funext fun i => e.apply_symm_apply _)
  have he := absorbed_polar hf h (post e.symm.toLinearMap x) (post e.symm.toLinearMap y)
  rw [show triangle K X Y = e from rfl,hx,hx] at he
  exact he

end
end PhasePrices.Parity
