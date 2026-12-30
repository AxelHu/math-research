module
public import PriceParity.OddDouble

@[expose] public section

/-!
# Cancelling a quadratic phase in odd characteristic

The phase and its negative give a hyperbolic pair. This makes
quadratic cancellation unconditional even against nonlinear
backgrounds, by the distribution argument.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def mix (K X : Type*) [Field K] [AddCommGroup X] [Module K X] : End K (X × X) where
  toFun z := (z.1 + z.2,z.1 - z.2)
  map_add' _ _ := by ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  map_smul' _ _ := by ext <;> simp [smul_add,smul_sub]

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma mix_bijective [Finite X] (ho : (2 : K) ≠ 0) :
    Function.Bijective (mix K X) := by
  apply Finite.injective_iff_bijective.mp
  intro u v h
  have hh (z : X × X) : mix K X (mix K X z) = (2 : End K (X × X)) z := by
    rw [← one_add_one_eq_two,LinearMap.add_apply]
    apply Prod.ext
    · change z.1 + z.2 + (z.1-z.2) = z.1+z.1
      abel
    change z.1 + z.2 - (z.1-z.2) = z.2+z.2
    abel
  apply ((End.isUnit_iff _).mp (two_end_unit ho)).1
  rw [← hh,← hh,h]

lemma polar_negative (f : Phase I X) (u v : Route L U X) :
    polar (-f) u v = -polar f u v := by
  have hh (w : Route L U X) : val (-f) w = -val f w := map_neg (cls L) _
  simp only [polar,hh]
  abel

lemma mix_polar {f : Phase I X} (hf : Quadratic L f) (u v : Route L U (X × X)) :
    polar (together f (-f)) (post (mix K X) u) (post (mix K X) v) =
    polar f (fst u + fst u) (snd v) + polar f (snd u) (fst v + fst v) := by
  rw [polar_together,polar_negative]
  change polar f (fst u + snd u) (fst v + snd v) +
    -polar f (fst u - snd u) (fst v - snd v) = _
  have hx (x y : Route L U X) : polar f x (-y) = -polar f x y := by
    rw [polar_symm,(hf.central y).neg_pair,polar_symm]
  have hy (x y z : Route L U X) : polar f (x+y) z = polar f x z + polar f y z :=
    hf.central y x z
  simp only [sub_eq_add_neg,hy,Central.split (hf.central _),hx,Central.neg_pair (hf.central _)]
  abel

theorem opposite_plane [Finite X] [FiniteDimensional K X] (hd : ScalarDetection L)
    (ho : (2 : K) ≠ 0) {f : Phase I X} (hf : Quadratic L f) :
    AffineEq L (together f (-f)) (plane f) := by
  let D := LinearEquiv.ofBijective (2 : End K X) ((End.isUnit_iff _).mp (two_end_unit ho))
  apply compare_forms hd (LinearEquiv.ofBijective (mix K X) (mix_bijective ho))
    (D.prodCongr (LinearEquiv.refl K X))
  intro W _ _ x y
  refine (mix_polar hf x y).trans ?_
  rw [hf.plane_formula]
  have hh (u : Route L W (X × X)) :
      fst (post (D.prodCongr (LinearEquiv.refl K X)).toLinearMap u) = fst u + fst u := by
    change post (2 : End K X) (fst u) = _
    rw [← one_add_one_eq_two,post_add,post_one]
  rw [hh,hh]
  rfl

theorem odd_cancel_quad (hd : ScalarDetection L) (ho : (2 : K) ≠ 0)
    {a : Code K I} (ha : Quadratic L a.phase) {x y : States L}
    (h : x + code L a = y + code L a) : x = y := by
  let b : Code K I := ⟨a.space,-a.phase⟩
  have hh : code L a + code L b = hyp L a :=
    (code_eq L _ _).mpr (opposite_plane hd ho ha)
  apply hyper_cancel L a ha
  rw [← hh,add_comm _ x,add_comm _ y,← add_assoc,← add_assoc,h]


end
end PhasePrices.Parity
