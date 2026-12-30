module
public import PriceParity.Norm

@[expose] public section

/-!
# The norm system of a product is its join
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {b : Phase I Y} {c : Phase I Z} {d : Phase I U}

omit [Fintype J] [Nonempty J] in
lemma first_zero (x : Route L X Y) :
    snd (post (LinearMap.inl K Y Z) x) = (0 : Route L X Z) := rfl

omit [Fintype J] [Nonempty J] in
lemma second_zero (x : Route L X Z) :
    fst (post (LinearMap.inr K Y Z) x) = (0 : Route L X Y) := rfl

lemma transfer_inl (L : J → I → K) (b : Phase I Y) (c : Phase I Z) :
    Transfer L b (together b c) (LinearMap.inl K Y Z) (LinearMap.fst K Y Z) := by
  constructor
  intro W _ _ x y
  rw [polar_together,first_zero,polar_zero,add_zero]
  rfl

lemma transfer_inr (L : J → I → K) (b : Phase I Y) (c : Phase I Z) :
    Transfer L c (together b c) (LinearMap.inr K Y Z) (LinearMap.snd K Y Z) := by
  constructor
  intro W _ _ x y
  rw [polar_together,second_zero,polar_zero,zero_add]
  rfl

lemma Covered.left (L : J → I → K) (b : Phase I Y) (c : Phase I Z) :
    Covered L b (together b c) := by
  constructor
  intro W _ _ x A ha
  obtain ⟨C,D,F,R,h⟩ := ha
  have ht := h.bg.comp (transfer_inl L b c)
  have hb := h.back.comp (LinearMap.fst K Y Z)
  exact ⟨_,_,F,R,ht.symm.small_other hb,hb,h.error,h.reverse,ht,h.adj,h.value⟩

lemma Covered.right (L : J → I → K) (b : Phase I Y) (c : Phase I Z) :
    Covered L c (together b c) := by
  constructor
  intro W _ _ x A ha
  obtain ⟨C,D,F,R,h⟩ := ha
  have ht := h.bg.comp (transfer_inr L b c)
  have hb := h.back.comp (LinearMap.snd K Y Z)
  exact ⟨_,_,F,R,ht.symm.small_other hb,hb,h.error,h.reverse,ht,h.adj,h.value⟩

lemma Covered.join [CharP K 2] (h₁ : Covered L b d) (h₂ : Covered L c d) :
    Covered L (together b c) d := by
  constructor
  intro W _ _ x A ha
  obtain ⟨C,D,F,R,h⟩ := ha
  let C₁ := (LinearMap.fst K Y Z).comp C
  let C₂ := (LinearMap.snd K Y Z).comp C
  let D₁ := D.comp (LinearMap.inl K Y Z)
  let D₂ := D.comp (LinearMap.inr K Y Z)
  have ht := h.bg.comp (transfer_inl L b c).symm
  have hs := h.bg.comp (transfer_inr L b c).symm
  have hu : Small L x D₁ := h.back.comp _
  have hv : Small L x D₂ := h.back.comp _
  have h₃ : InNorm L b x (D₁.comp C₁+F+R) :=
    ⟨C₁,D₁,F,R,ht.symm.small_other hu,hu,h.error,h.reverse,ht,h.adj,rfl⟩
  have h₄ : InNorm L c x (D₂.comp C₂) :=
    ⟨C₂,D₂,0,0,Represents.one hs (hs.symm.small_other hv) hv⟩
  have he : D.comp C = D₁.comp C₁ + D₂.comp C₂ := by
    apply LinearMap.ext
    intro z
    change D (C z) = D ((C z).1,0) + D (0,(C z).2)
    rw [← map_add]
    simp
  rw [h.value,he,show D₁.comp C₁ + D₂.comp C₂ + F + R =
    D₁.comp C₁ + F + R + D₂.comp C₂ by abel]
  exact (h₁.act x _ h₃).add (h₂.act x _ h₄)

theorem covered_iff [CharP K 2] :
    Covered L (together b c) d ↔ Covered L b d ∧ Covered L c d :=
  ⟨fun h => ⟨(Covered.left ..).trans h,(Covered.right ..).trans h⟩,
    fun h => h.1.join h.2⟩

end
end PhasePrices.Parity
