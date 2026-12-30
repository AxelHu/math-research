module
public import PriceParity.Routes

@[expose] public section

/-!
# Phase comparisons are closed under composition and inversion
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y} {h : Phase I Z}

omit [Fintype I] in
lemma affine_apply (g : Phase I Y) (T : X →ₗ[K] Y) (t : I → Y)
    (w : I → X) : affine g T t w = g (fun i => T (w i) + t i) := rfl

lemma AffineEq.refl (L : J → I → K) (f : Phase I X) : AffineEq L f f := by
  refine ⟨LinearEquiv.refl _ _,0,?_⟩
  exact congrArg (cls L) (funext fun w => by simp [affine])

lemma inverse_comparison {f : Phase I X} {g : Phase I Y} (e : X ≃ₗ[K] Y) {t : I → Y}
    (h : cls L f = cls L (affine g e.toLinearMap t)) :
    cls L g = cls L (affine f e.symm.toLinearMap (fun i => -e.symm (t i))) := by
  let b : I → X := fun i => -e.symm (t i)
  let x : Route L Y X := post e.symm.toLinearMap (identity L) + fixed L b
  have hx : post e.toLinearMap x + fixed L t = identity L := by
    apply Subtype.ext
    funext w i
    change e (e.symm (w i) + -e.symm (t i)) + t i = w i
    rw [map_add,map_neg,e.apply_symm_apply,e.apply_symm_apply,neg_add_cancel_right]
  have hv := pull h x
  rw [val_affine,hx] at hv
  exact hv.symm

lemma AffineEq.symm (h : AffineEq L f g) : AffineEq L g f := by
  obtain ⟨e,t,he⟩ := h
  exact ⟨e.symm,_,inverse_comparison e he⟩

lemma AffineEq.trans (h₁ : AffineEq L f g) (h₂ : AffineEq L g h) : AffineEq L f h := by
  obtain ⟨e,t,he⟩ := h₁
  obtain ⟨d,s,hd⟩ := h₂
  let b : I → Z := fun i => d (t i) + s i
  let x : Route L X Y := post e.toLinearMap (identity L) + fixed L t
  have hx : post d.toLinearMap x + fixed L s =
      post (e.trans d).toLinearMap (identity L) + fixed L b := by
    apply Subtype.ext
    funext w i
    change d (e (w i) + t i) + s i = d (e (w i)) + (d (t i) + s i)
    rw [map_add,add_assoc]
  have hv := pull hd x
  rw [val_affine,hx] at hv
  exact ⟨e.trans d,b,he.trans hv⟩

lemma AffineEq.join (h₁ : AffineEq L f g) {V : Type u} [AddCommGroup V] [Module K V]
    {k : Phase I V} (h₂ : AffineEq L h k) :
    AffineEq L (together f h) (together g k) := by
  obtain ⟨e,t,he⟩ := h₁
  obtain ⟨d,s,hd⟩ := h₂
  let b : I → Y × V := fun i => (t i,s i)
  refine ⟨e.prodCongr d,b,?_⟩
  rw [← val_id,← val_id L (affine _ _ _),val_affine,val_together,val_together,
    pull he,pull hd,val_affine,val_affine]
  rfl

end
end PhasePrices.Parity
