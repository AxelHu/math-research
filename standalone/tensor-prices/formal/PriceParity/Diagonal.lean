module
public import PriceParity.Cubic
public import PriceParity.Crossed

@[expose] public section

/-!
# The diagonal transfer with an output translation

The transfer of a whole product yields one transfer for every block.
If the last blocks are square, failure of the invertible branch
already gives a crossed cancellation.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def translate (f : Phase I X) (t : I → X) : Phase I X :=
  fun w => f (w+t)

omit [Fintype I] in
lemma translate_back (f : Phase I X) (t : I → X) :
    translate (translate f t) (-t) = f := by
  funext w
  rw [translate,translate,neg_add_cancel_right]

lemma Small.shift {f : Phase I X} {T : Y →ₗ[K] X} (h : Small L f T)
    (t : I → X) : Small L (translate f t) T := by
  constructor
  intro W _ _ x u v
  change polar (affine f (LinearMap.id (R := K)) t) (u+post T x) v =
    polar (affine f (LinearMap.id (R := K)) t) u v +
      polar (affine f (LinearMap.id (R := K)) t) (post T x) v
  rw [(h.act x).translate,polar_shift,polar_shift,add_right_comm,
    h.act x (u + fixed L t) v]
  abel

lemma Small.unshift {f : Phase I X} {T : Y →ₗ[K] X} {t : I → X}
    (h : Small L (translate f t) T) : Small L f T := by
  have hh := h.shift (-t)
  rwa [translate_back] at hh

lemma full_transfer {f : Phase I X} {g : Phase I Y} (e : X ≃ₗ[K] Y) {t : I → Y}
    (he : cls L f = cls L (affine g e.toLinearMap t)) :
    Transfer L f (translate g t) e.toLinearMap e.symm.toLinearMap := by
  constructor
  intro W _ _ x y
  rw [polar_pull he,polar_affine]
  have hu : post e.toLinearMap (post e.symm.toLinearMap y) = y :=
    Subtype.ext (funext fun w => funext fun i => e.apply_symm_apply (y.val w i))
  rw [hu]
  exact polar_shift g _ _ _

variable (e : (X × Z) ≃ₗ[K] (Y × Z))
    {f : Phase I X} {g : Phase I Y} {h : Phase I Z} {t : I → Y × Z}

lemma input_last (x : Route L U (X × Z)) (z : Route L U Z)
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t)) :
    polar (translate h (fun i => (t i).2)) (snd (post e.toLinearMap x)) z =
      polar (together f h) x (post e.symm.toLinearMap (pair 0 z)) := by
  have ht := (full_transfer e he).act x (pair 0 z)
  have hu : translate (together g h) t =
      together (translate g (fun i => (t i).1)) (translate h (fun i => (t i).2)) := rfl
  rwa [hu,polar_together,fst_pair,snd_pair,polar_zero_right,zero_add] at ht

lemma last_transfer
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t)) :
    Transfer L h (translate h (fun i => (t i).2)) (last e) (last e.symm) := by
  constructor
  intro W _ _ x y
  have ht := input_last e (pair 0 x) y he
  rwa [last_post,polar_together,fst_pair,snd_pair,polar_zero,zero_add,last_post] at ht

theorem cancel_nonunit [Finite Z]
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t))
    (hs : NoSplit L h) (hn : ¬ Quadratic L h) (ha : ¬ IsUnit (last e)) :
    AffineEq L f g := by
  rcases (last_transfer e he).dichotomy hs with hu|⟨hu,hv⟩
  · exfalso
    apply ha
    apply (End.isUnit_iff _).mpr
    apply Finite.injective_iff_bijective.mp
    intro x y hxy
    exact ((End.isUnit_iff _).mp hu).1 (congrArg (last e.symm) hxy)
  exact cancel_crossed e he hs hn hu.unshift hv

end
end PhasePrices.Parity
