module
public import PriceParity.Transfer

@[expose] public section

/-!
# The paired shift identity in characteristic two

Adding the same central shift to both copies kills its self-pairing.
No assumption of ordinary quadraticity is needed.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I X} {b : Phase I Y}
    {x y r s : Route L U X}

lemma polar_perturb (hr : Central f r) (hs : Central f s) (x y : Route L U X) :
    polar f (x+r) (y+s) =
      polar f x y + polar f r y + (polar f x s + polar f r s) := by
  rw [hs.right,hr x y,hr x s]

lemma polar_twin [CharP K 2] (hr : Central f r) (hs : Central f s)
    (x w y v : Route L U X) :
    polar f (x+r) (y+s) + polar f (w+r) (v+s) =
      polar f x y + polar f w v + (polar f r (y+v) + polar f (x+w) s) := by
  rw [polar_perturb hr hs,polar_perturb hr hs,hr.split,hs.split_left]
  calc
    _ = polar f x y + polar f w v +
        (polar f r y + polar f r v + (polar f x s + polar f w s)) +
        (polar f r s + polar f r s) := by abel
    _ = _ := by rw [hr.double,add_zero]

/-- Pull the second phase to the coordinates of the first before
stating the bilateral identity. -/
structure Bilateral (L : J → I → K) (f g : Phase I X) (A : End K X) : Prop where
  unit : IsUnit (1+A)
  small : Small L f A
  act : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X),
    polar g x y = polar f (x + post A x) y

variable {A F R : End K X} {C : X →ₗ[K] Y} {D : Y →ₗ[K] X}

lemma Bilateral.expand (h : Bilateral L f g A) (x y : Route L U X) :
    polar g x y = polar f x y + polar f (post A x) y := by
  rw [h.act,h.small.act x]

lemma Bilateral.symm (h : Bilateral L f g A) : Transfer L f f A A := by
  constructor
  intro W _ _ u v
  have he := polar_symm g u v
  rw [h.expand,h.expand,polar_symm f v u,polar_symm f (post A v)] at he
  exact add_left_cancel he

/-- A representative of the norm-system condition. The adjoints
are data, without any uniqueness or nonsingularity assumption. -/
structure Represents (L : J → I → K) (f : Phase I X) (b : Phase I Y)
    (A : End K X) (C : X →ₗ[K] Y) (D : Y →ₗ[K] X) (F R : End K X) : Prop where
  into : Small L b C
  back : Small L f D
  error : Small L f F
  reverse : Small L f R
  bg : Transfer L f b C D
  adj : Transfer L f f F R
  value : A = D.comp C + F + R

lemma Represents.expand (h : Represents L f b A C D F R) (x y : Route L U X) :
    polar f (post A x) y =
      polar b (post C x) (post C y) + polar f (post F x) y + polar f x (post F y) := by
  rw [h.value,post_add,post_add,h.reverse.act x,h.error.act x,post_comp,
    h.bg.symm.act,h.adj.symm.act]

lemma Bilateral.twin [CharP K 2] (h : Bilateral L f g A)
    (x w y v : Route L U X) :
    polar g x y + polar g w v = polar f x y + polar f w v +
      (polar f (post A x) (y+v) + polar f (x+w) (post A y) +
        polar f (post A (x+w)) (y+v)) := by
  rw [h.expand,h.expand,← h.symm.act (x+w) y,
    (h.small.act x).split,(h.small.act (x+w)).split,map_add,
    h.small.act w,h.small.act w]
  let t := polar f (post A x) y + polar f (post A x) v + polar f (post A w) y
  calc
    _ = polar f x y + polar f w v + (polar f (post A x) y + polar f (post A w) v) := by abel
    _ = _ := by
      have ht : t+t=0 := by
        unfold t
        rw [add_add_add_comm,add_add_add_comm (polar f (post A x) y),
          (h.small.act x).double,(h.small.act x).double,(h.small.act w).double,add_zero,add_zero]
      conv_lhs => rw [← add_zero (polar f x y + polar f w v + _),← ht]
      unfold t
      abel

end
end PhasePrices.Parity
