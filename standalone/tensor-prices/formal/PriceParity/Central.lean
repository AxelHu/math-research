module
public import PriceParity.Routes

@[expose] public section

/-!
# Restricted biadditivity in the actual phase quotient

All variables in an identity may depend jointly on all source
letters. A central direction has a biadditive second difference
with any other direction. This is the only property needed of
the third-difference radical.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def polar (f : Phase I X) (x y : Route L U X) : Values L U :=
  val f (x+y) - val f x - val f y

variable {f : Phase I X} {x y z : Route L U X}

lemma polar_symm (f : Phase I X) (x y : Route L U X) :
    polar f x y = polar f y x := by
  rw [polar,polar,add_comm x y]
  abel

lemma polar_zero (f : Phase I X) (x : Route L U X) : polar f 0 x = 0 := by
  rw [polar,zero_add,val_zero,sub_zero,sub_self]

lemma polar_zero_right (f : Phase I X) (x : Route L U X) : polar f x 0 = 0 := by
  rw [polar_symm,polar_zero]

def Central (f : Phase I X) (z : Route L U X) : Prop :=
  ∀ x y, polar f (x+z) y = polar f x y + polar f z y

lemma central_zero (f : Phase I X) : Central f (0 : Route L U X) :=
  fun x y => by rw [add_zero,polar_zero,add_zero]

lemma Central.add (hx : Central f x) (hy : Central f y) : Central f (x+y) := by
  intro u v
  rw [← add_assoc,hy,hx,hy,add_assoc]

lemma Central.split (hz : Central f z) (x y : Route L U X) :
    polar f z (x+y) = polar f z x + polar f z y := by
  have h := hz x y
  rw [polar,polar,polar,show x+z = z+x from add_comm ..,
    show z+x+y = z+(x+y) from add_assoc ..] at h
  rw [polar,polar,polar]
  exact sub_eq_zero.mp (by
    calc
      _ = (val f (z+(x+y)) - val f (z+x) - val f y) -
        ((val f (x+y) - val f x - val f y) +
          (val f (z+y) - val f z - val f y)) := by abel
      _ = 0 := sub_eq_zero.mpr h)

lemma Central.split_left (hz : Central f z) (x y : Route L U X) :
    polar f (x+y) z = polar f x z + polar f y z := by
  rw [polar_symm,hz.split,polar_symm f z x,polar_symm f z y]

lemma Central.right (hz : Central f z) (x y : Route L U X) :
    polar f x (y+z) = polar f x y + polar f x z := by
  rw [polar_symm,hz,polar_symm f y x,polar_symm f z x]

lemma Central.double [CharP K 2] (hz : Central f z) (x : Route L U X) :
    polar f z x + polar f z x = 0 := by
  have h : z + z = 0 := by
    rw [← two_smul K z,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,zero_smul]
  rw [← hz z x,h,polar_zero]

lemma polar_pair (f : Phase I X) (g : Phase I Y)
    (x z : Route L U X) (y w : Route L U Y) :
    polar (together f g) (pair x y) (pair z w) = polar f x z + polar g y w := by
  simp only [polar,← pair_add,val_pair]
  abel

lemma polar_together (f : Phase I X) (g : Phase I Y)
    (x y : Route L U (X × Y)) : polar (together f g) x y =
    polar f (fst x) (fst y) + polar g (snd x) (snd y) := by
  simp only [polar,val_together,fst_add,snd_add]
  abel

lemma polar_shift (f : Phase I X) (x y : Route L U X) (t : I → X) :
    polar (affine f (LinearMap.id (R := K)) t) x y =
      polar f (x + fixed L t) y - polar f (fixed L t) y := by
  have ht : val f (fixed L t : Route L U X) = 0 := val_const (identity L) (f t)
  have hu (x : Route L U X) : post (LinearMap.id (R := K)) x = x := rfl
  simp only [polar,val_affine,hu,ht,add_right_comm x y (fixed L t),add_comm y (fixed L t)]
  abel

lemma Central.translate (hx : Central f x) (y : Route L U X) (t : I → X) :
    polar (affine f (LinearMap.id (R := K)) t) x y = polar f x y := by
  rw [polar_shift,add_comm,hx,add_sub_cancel_left]

end
end PhasePrices.Parity
