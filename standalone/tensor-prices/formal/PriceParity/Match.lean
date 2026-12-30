module
public import PriceParity.Blocks
public import PriceParity.Admissible

@[expose] public section

/-!
# Ambient norm witnesses from a matched factor

The complement of the matched output already represents the twist.
An inclusion certificate can change this background without touching
the two matched phases.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {V : Type u} [AddCommGroup V] [Module K V]
    {f : Phase I X} {g : Phase I Y} {b : Phase I U} {c : Phase I V}
    {T : X →ₗ[K] Y} {S : Y →ₗ[K] X}

lemma Transfer.unshift {t : I → Y} (h : Transfer L f (translate g t) T S)
    (ht : Small L g T) : Transfer L f g T S := by
  constructor
  intro W _ _ x y
  exact ((ht.act x).translate y t).symm.trans (h.act x y)

lemma zero_small (L : J → I → K) (f : Phase I X) :
    Small L f (0 : End K X) :=
  ⟨fun x => by rw [post_zero]; exact central_zero _⟩

lemma Represents.one (h : Transfer L f g T S) (ht : Small L g T) (hs : Small L f S) :
    Represents L f g (S.comp T) T S 0 0 := by
  refine ⟨ht,hs,zero_small L f,zero_small L f,h,?_,by rw [add_zero,add_zero]⟩
  constructor
  intro W _ _ x y
  rw [post_zero,post_zero,polar_zero,polar_zero_right]

variable (e : (U × X) ≃ₗ[K] (V × Y)) {t : I → V × Y}

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma blocks_char_two [CharP K 2] :
    (mainBlock e.symm).comp (mainBlock e) =
      (1 : End K X) + (backBlock e).comp (otherBlock e) := by
  let C := (backBlock e).comp (otherBlock e)
  have hz : C+C = 0 := char_two K C
  rw [← blocks_id e,add_comm C,add_assoc,hz,add_zero]

theorem match_admissible [CharP K 2]
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t))
    (hp : Function.Bijective (mainBlock e)) (hd : Function.Bijective (mainBlock e.symm)) :
    Admissible L f g c := by
  let P := LinearEquiv.ofBijective (mainBlock e) hp
  obtain ⟨hs,ht⟩ := blocks_small e he hd.2
  have hw := (blocks_other e he).unshift ht
  refine ⟨P,(fun i => (t i).2),_,_,_,_,_,⟨?_,hs.comp _,?_⟩,Represents.one hw ht hs⟩
  · rw [← blocks_char_two e,End.isUnit_iff]
    exact hd.comp hp
  intro W _ _ x y
  have hh := (blocks_main e he).symm.act (post (mainBlock e) x) y
  rw [← post_comp,blocks_char_two,post_add,post_one] at hh
  rw [polar,polar] at hh
  rw [← map_add (post (mainBlock e))] at hh
  exact hh.symm

theorem blocks_bijective [Finite X] [Finite Y]
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t))
    (hf : NoSplit L f) (hg : NoSplit L (translate g (fun i => (t i).2)))
    (hn : ¬ Small L g (mainBlock e)) :
    Function.Bijective (mainBlock e) ∧ Function.Bijective (mainBlock e.symm) := by
  have h := blocks_main e he
  obtain hu : IsUnit ((mainBlock e.symm).comp (mainBlock e)) :=
    (h.dichotomy hf).resolve_right (fun hs => hn hs.1.unshift)
  obtain hv : IsUnit ((mainBlock e).comp (mainBlock e.symm)) :=
    (h.symm.dichotomy hg).resolve_right (fun hs => hn hs.2.unshift)
  have hr := (End.isUnit_iff _).mp hu
  have hs := (End.isUnit_iff _).mp hv
  constructor
  · refine ⟨fun x y hxy => hr.1 (congrArg (mainBlock e.symm) hxy),fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hs.2 y
    exact ⟨mainBlock e.symm x,rfl⟩
  refine ⟨fun x y hxy => hs.1 (congrArg (mainBlock e) hxy),fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hr.2 y
  exact ⟨mainBlock e x,rfl⟩

theorem matched_of_crossing [Finite X] [Finite Y] [CharP K 2]
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t))
    (hf : NoSplit L f) (hg : NoSplit L (translate g (fun i => (t i).2)))
    (hn : ¬ Small L g (mainBlock e)) : Admissible L f g c := by
  obtain ⟨hp,hd⟩ := blocks_bijective e he hf hg hn
  exact match_admissible e he hp hd


end
end PhasePrices.Parity
