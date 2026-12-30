module
public import PriceParity.Local

@[expose] public section

/-!
# Route calculus for linear and affine substitutions
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

section
omit [Fintype J] [Nonempty J]

lemma post_comp (T : Y →ₗ[K] Z) (S : X →ₗ[K] Y) (x : Route L U X) :
    post (T.comp S) x = post T (post S x) := rfl

lemma post_mul (T S : End K X) (x : Route L U X) :
    post (T*S) x = post T (post S x) := rfl

lemma post_one (x : Route L U X) : post (1 : End K X) x = x := rfl

lemma post_add (S T : X →ₗ[K] Y) (x : Route L U X) :
    post (S+T) x = post S x + post T x := rfl

lemma post_sub (S T : X →ₗ[K] Y) (x : Route L U X) :
    post (S-T) x = post S x - post T x := rfl

lemma post_zero (x : Route L U X) :
    post (0 : X →ₗ[K] Y) x = 0 := rfl

def pair (x : Route L U X) (y : Route L U Y) : Route L U (X × Y) :=
  post (LinearMap.inl K X Y) x + post (LinearMap.inr K X Y) y

lemma pair_at (x : Route L U X) (y : Route L U Y) (w : I → U) (i : I) :
    (pair x y).val w i = (x.val w i,y.val w i) := by
  change (x.val w i, (0 : Y)) + ((0 : X),y.val w i) = _
  simp

def fst (x : Route L U (X × Y)) : Route L U X := post (LinearMap.fst K X Y) x
def snd (x : Route L U (X × Y)) : Route L U Y := post (LinearMap.snd K X Y) x

lemma fst_pair (x : Route L U X) (y : Route L U Y) : fst (pair x y) = x := by
  apply Subtype.ext
  funext w i
  exact congrArg Prod.fst (pair_at x y w i)

lemma snd_pair (x : Route L U X) (y : Route L U Y) : snd (pair x y) = y := by
  apply Subtype.ext
  funext w i
  exact congrArg Prod.snd (pair_at x y w i)

lemma pair_parts (x : Route L U (X × Y)) : pair (fst x) (snd x) = x :=
  Subtype.ext (funext fun w => funext fun i => pair_at _ _ w i)

lemma pair_add (x v : Route L U X) (y w : Route L U Y) :
    pair (x+v) (y+w) = pair x y + pair v w := by
  simp only [pair,map_add]
  abel

lemma fst_add (x y : Route L U (X × Y)) : fst (x+y) = fst x + fst y :=
  map_add _ _ _

lemma snd_add (x y : Route L U (X × Y)) : snd (x+y) = snd x + snd y :=
  map_add _ _ _

lemma post_fixed (T : X →ₗ[K] Y) (t : I → X) :
    post T (fixed L t : Route L U X) = fixed L (fun i => T (t i)) := rfl

end

def together (f : Phase I X) (g : Phase I Y) : Phase I (X × Y) :=
  fun w => f (fun i => (w i).1) + g (fun i => (w i).2)

lemma val_together (f : Phase I X) (g : Phase I Y) (x : Route L U (X × Y)) :
    val (together f g) x = val f (fst x) + val g (snd x) :=
  map_add (cls L) (f ∘ (fst x).val) (g ∘ (snd x).val)

lemma val_pair (f : Phase I X) (g : Phase I Y) (x : Route L U X) (y : Route L U Y) :
    val (together f g) (pair x y) = val f x + val g y := by
  rw [val_together,fst_pair,snd_pair]

def affine (g : Phase I Y) (T : X →ₗ[K] Y) (t : I → Y) : Phase I X :=
  fun w => g (fun i => T (w i) + t i)

lemma val_affine (g : Phase I Y) (T : X →ₗ[K] Y) (t : I → Y) (x : Route L U X) :
    val (affine g T t) x = val g (post T x + fixed L t) := rfl

def AffineEq (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (e : X ≃ₗ[K] Y) (t : I → Y), cls L f = cls L (affine g e.toLinearMap t)

lemma cls_eq_iff (L : J → I → K) (f g : Phase I X) :
    cls L f = cls L g ↔ ∃ a : J → X → UnitAddCircle, ∀ x,
      f x - g x = ∑ j, a j (read L j x) := by
  rw [← sub_eq_zero,← map_sub]
  exact QuotientAddGroup.eq_zero_iff (N := localPhases L X) (f-g)

end
end PhasePrices.Parity
