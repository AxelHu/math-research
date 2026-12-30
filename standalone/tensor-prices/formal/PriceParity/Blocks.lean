module
public import PriceParity.Diagonal
public import PriceParity.Twin

@[expose] public section

/-!
# The matched and unmatched blocks of an affine comparison

Represent both remaining products by arbitrary background phases.
The output background is translated along with its matched factor.
Each off-diagonal map has central image as soon as the diagonal
block of the inverse is onto.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {V : Type u} [AddCommGroup V] [Module K V]
    {f : Phase I X} {g : Phase I Y} {T : X →ₗ[K] Y} {S : Y →ₗ[K] X}

lemma Transfer.small_other (h : Transfer L f g T S) (ht : Small L g T) :
    Small L f S := by
  constructor
  intro W _ _ y
  apply central_iff.mpr
  intro x z
  rw [h.symm.cubic_first,cubic_rotate]
  exact (central_iff.mp (ht.act x)) _ _

variable (e : (U × X) ≃ₗ[K] (V × Y))
    {b : Phase I U} {c : Phase I V} {t : I → V × Y}

def mainBlock : X →ₗ[K] Y :=
  (LinearMap.snd K V Y).comp (e.toLinearMap.comp (LinearMap.inr K U X))

def otherBlock : X →ₗ[K] V :=
  (LinearMap.fst K V Y).comp (e.toLinearMap.comp (LinearMap.inr K U X))

def backBlock : V →ₗ[K] X :=
  (LinearMap.snd K U X).comp (e.symm.toLinearMap.comp (LinearMap.inl K V Y))

lemma blocks_id : backBlock e ∘ₗ otherBlock e + (mainBlock e.symm).comp (mainBlock e) =
    (1 : End K X) := by
  refine LinearMap.ext fun x => ?_
  have hu := e.symm_apply_apply (0,x)
  have hh : e (0,x) = ((e (0,x)).1,0) + (0,(e (0,x)).2) := by simp
  rw [hh,map_add] at hu
  exact congrArg Prod.snd hu

omit [Fintype J] [Nonempty J] in
lemma blocks_forward (x : Route L Z X) :
    post e.toLinearMap (pair 0 x) =
      pair (post (otherBlock e) x) (post (mainBlock e) x) := by
  apply Subtype.ext
  funext w i
  change e ((pair (0 : Route L Z U) x).val w i) = _
  rw [pair_at,pair_at]
  rfl

omit [Fintype J] [Nonempty J] in
lemma blocks_back (v : Route L Z V) (y : Route L Z Y) :
    snd (post e.symm.toLinearMap (pair v y)) =
      post (backBlock e) v + post (mainBlock e.symm) y := by
  unfold pair
  rw [map_add,snd_add]
  rfl

lemma blocks_transfer
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t))
    (x : Route L Z X) (v : Route L Z V) (y : Route L Z Y) :
    polar (translate c (fun i => (t i).1)) (post (otherBlock e) x) v +
      polar (translate g (fun i => (t i).2)) (post (mainBlock e) x) y =
    polar f x (post (backBlock e) v + post (mainBlock e.symm) y) := by
  have hh := (full_transfer e he).act (pair 0 x) (pair v y)
  have hu : translate (together c g) t =
      together (translate c (fun i => (t i).1)) (translate g (fun i => (t i).2)) := rfl
  rwa [hu,blocks_forward,polar_pair,polar_together,fst_pair,snd_pair,
    polar_zero,zero_add,blocks_back] at hh

lemma blocks_main
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t)) :
    Transfer L f (translate g (fun i => (t i).2)) (mainBlock e) (mainBlock e.symm) := by
  constructor
  intro W _ _ x y
  simpa only [polar_zero_right,map_zero,zero_add] using blocks_transfer e he x 0 y

lemma blocks_other
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t)) :
    Transfer L f (translate c (fun i => (t i).1)) (otherBlock e) (backBlock e) := by
  constructor
  intro W _ _ x v
  simpa only [polar_zero_right,map_zero,add_zero] using blocks_transfer e he x v 0

theorem blocks_small
    (he : cls L (together b f) = cls L (affine (together c g) e.toLinearMap t))
    (hs : Function.Surjective (mainBlock e.symm)) :
    Small L f (backBlock e) ∧ Small L c (otherBlock e) := by
  suffices hd : Small L f (backBlock e) from
    ⟨hd,((blocks_other e he).symm.small_other hd).unshift⟩
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr hs)
  constructor
  intro W _ _ v u x
  have hu : post (mainBlock e.symm) (post R u) = u := by
    rw [← post_comp,hR]
    rfl
  have hh := blocks_transfer e he x v (post R u)
  rw [(blocks_other e he).act,(blocks_main e he).act,hu] at hh
  rw [polar_symm,add_comm,← hh,polar_symm f u x,polar_symm f (post (backBlock e) v) x,add_comm]

end
end PhasePrices.Parity
