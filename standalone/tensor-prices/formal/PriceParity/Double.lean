module
public import PriceParity.Twin

@[expose] public section

/-!
# The double shear, at the level of the two polarizations

In independent coordinates (x,w,t), replace the first two entries
by (x+δ,w+δ), where δ=A x + D t + F (x+w). Add C (x+w) to t.
The third coordinate may carry an arbitrary nonlinear phase.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f g : Phase I X} {b : Phase I Y}
    {A F R : End K X} {C : X →ₗ[K] Y} {D : Y →ₗ[K] X}

def change (A : End K X) (D : Y →ₗ[K] X) (F : End K X)
    (x u : Route L U X) (t : Route L U Y) : Route L U X :=
  post A x + post D t + post F u

lemma Represents.central_change (h : Represents L f b A C D F R) (h₁ : Small L f A)
    (x u : Route L U X) (t : Route L U Y) : Central f (change A D F x u t) :=
  ((h₁.act x).add (h.back.act t)).add (h.error.act u)

lemma Represents.cross [CharP K 2] (h : Represents L f b A C D F R)
    (x y u v : Route L U X) (t s : Route L U Y) :
    polar f (change A D F x u t) v + polar f u (change A D F y v s) +
      polar b (t + post C u) (s + post C v) =
    polar f (post A x) v + polar f u (post A y) + polar f (post A u) v +
      polar b t s := by
  rw [Parity.change,Parity.change,h.error.act u,(h.error.act v).right,
    h.back.act t,(h.back.act s).right,polar_perturb (h.into.act u) (h.into.act v),
    h.expand u v,h.bg.symm.act t,← h.bg.act u s]
  calc
    _ = polar f (post A x) v + polar f u (post A y) +
        (polar b (post C u) (post C v) + polar f (post F u) v + polar f u (post F v)) +
        polar b t s + (polar b (post C u) s + polar b (post C u) s) +
          (polar b t (post C v) + polar b t (post C v)) := by abel
    _ = _ := by
      rw [(h.into.act u).double,polar_symm b t (post C v),(h.into.act v).double,
        add_zero,add_zero]

theorem double_polar [CharP K 2] (h₁ : Bilateral L f g A)
    (h : Represents L f b A C D F R)
    (x w y z : Route L U X) (t s : Route L U Y) :
    let r := change A D F x (x+w) t
    let k := change A D F y (y+z) s
    polar f (x+r) (y+k) + polar f (w+r) (z+k) +
      polar b (t + post C (x+w)) (s + post C (y+z)) =
    polar g x y + polar g w z + polar b t s := by
  dsimp only
  rw [polar_twin (h.central_change h₁.small _ _ _) (h.central_change h₁.small _ _ _),h₁.twin,
    add_assoc, h.cross,← add_assoc (polar f x y + polar f w z) _ (polar b t s)]

end
end PhasePrices.Parity
