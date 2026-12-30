module
public import PriceParity.Match

@[expose] public section

/-!
# Norm systems described by phase maps

A test records the first vertex of a symmetric morphism. The
witness retains both adjoint maps, including the error modulo
symmetrization. Addition of represented tests uses the two mixed
composites as extra error maps.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def InNorm (L : J → I → K) (b : Phase I Y) (f : Phase I X) (A : End K X) : Prop :=
  ∃ C D F R, Represents L f b A C D F R

structure Covered (L : J → I → K) (b : Phase I Y) (c : Phase I Z) : Prop where
  act : ∀ {W : Type u} [AddCommGroup W] [Module K W] (f : Phase I W) (A : End K W),
    InNorm L b f A → InNorm L c f A

variable {f : Phase I X} {b : Phase I Y} {c : Phase I Z} {d : Phase I U}
    {A B F R : End K X} {C : X →ₗ[K] Y} {D : Y →ₗ[K] X}

lemma Covered.refl (L : J → I → K) (b : Phase I Y) : Covered L b b :=
  ⟨fun _ _ h => h⟩

lemma Covered.trans (h₁ : Covered L b c) (h₂ : Covered L c d) : Covered L b d :=
  ⟨fun f A h => h₂.act f A (h₁.act f A h)⟩

lemma InNorm.add [CharP K 2] (ha : InNorm L b f A) (hb : InNorm L b f B) :
    InNorm L b f (A+B) := by
  obtain ⟨C,D,F,R,h⟩ := ha
  obtain ⟨G,H,E,S,k⟩ := hb
  have ht := k.bg.comp h.bg.symm
  have hu := h.back.comp G
  have hv := k.back.comp C
  refine ⟨C+G,D+H,F+E+D.comp G,R+S+H.comp C,
    h.into.add k.into,h.back.add k.back,(h.error.add k.error).add hu,
    (h.reverse.add k.reverse).add hv,h.bg.add k.bg k.into k.back,
    (h.adj.add k.adj k.error k.reverse).add ht hu hv,?_⟩
  rw [h.value,k.value,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add]
  let r := D.comp G + H.comp C
  calc
    _ = D.comp C + F + R + (H.comp G + E + S) + (r+r) := by rw [char_two K,add_zero]
    _ = _ := by unfold r; abel

lemma Admissible.change_context (h : Admissible L f d b) (hc : Covered L b c) :
    Admissible L f d c := by
  obtain ⟨P,t,A,C,D,F,R,ha,hb⟩ := h
  obtain ⟨C',D',F',R',hc'⟩ := hc.act f A ⟨C,D,F,R,hb⟩
  exact ⟨P,t,A,C',D',F',R',ha,hc'⟩

lemma Represents.transport (h : Represents L f b A C D F R) (e : Y ≃ₗ[K] Z)
    {t : I → Z} (he : cls L b = cls L (affine c e.toLinearMap t)) :
    InNorm L c f A := by
  have ht := h.bg.comp (full_transfer e he)
  have hb := h.back.comp e.symm.toLinearMap
  have hu := (ht.symm.small_other hb).unshift
  refine ⟨e.toLinearMap.comp C,D.comp e.symm.toLinearMap,F,R,
    hu,hb,h.error,h.reverse,ht.unshift hu,h.adj,?_⟩
  have hh : (D.comp e.symm.toLinearMap).comp (e.toLinearMap.comp C) = D.comp C :=
    LinearMap.ext fun x => congrArg D (e.symm_apply_apply (C x))
  rw [hh,h.value]

theorem AffineEq.covered (he : AffineEq L b c) : Covered L b c := by
  obtain ⟨e,t,h⟩ := he
  constructor
  intro W _ _ x A ha
  obtain ⟨C,D,F,R,hw⟩ := ha
  exact hw.transport e h

end
end PhasePrices.Parity
