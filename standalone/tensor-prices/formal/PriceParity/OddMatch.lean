module
public import PriceParity.UnitRoot

@[expose] public section

/-!
# A matched nonlinear pair in odd characteristic

The product ST of the two diagonal maps differs from the identity
by a small self-adjoint map. On an indecomposable nonlinear factor
it is unipotent, so a power of ST rectifies the comparison.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y} {b : Phase I Z}
    {T : X →ₗ[K] Y} {S : Y →ₗ[K] X} {A : End K X}

lemma compare_forms [FiniteDimensional K X] (hd : ScalarDetection L)
    (T : X ≃ₗ[K] Y) (R : X ≃ₗ[K] Z)
    (he : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X),
      polar g (post T.toLinearMap x) (post T.toLinearMap y) =
      polar b (post R.toLinearMap x) (post R.toLinearMap y)) :
    AffineEq L g b := by
  have h₁ : AffineEq L (affine g T.toLinearMap 0) g := ⟨T,0,rfl⟩
  have h₂ : AffineEq L (affine g T.toLinearMap 0) b := by
    refine ⟨R,0,hd.identify ?_⟩
    intro W _ _ x y
    rw [polar_linear,polar_linear,he]
  exact h₁.symm.trans h₂

lemma translated_eq (L : J → I → K) (g : Phase I Y) (t : I → Y) :
    AffineEq L (translate g t) g := ⟨LinearEquiv.refl K _,t,rfl⟩

lemma Transfer.minus_one (h : Transfer L f f A A) (hs : Small L f (A-1)) :
    Transfer L f f (A-1) (A-1) := by
  constructor
  intro W _ _ x y
  have hh := h.act x y
  have he (v : Route L W X) : post A v = v + post (A-1) v := by
    rw [post_sub,post_one,add_sub_cancel]
  rw [he,he,hs.act x,(hs.act y).right] at hh
  exact add_left_cancel hh

theorem unipotent_match [Finite X] [FiniteDimensional K X] (hd : ScalarDetection L)
    (ho : (2 : K) ≠ 0) (hf : NoSplit L f) (hn : ¬ Quadratic L f)
    (h : Transfer L f g T S) (ht : Function.Bijective T) (hs : Function.Bijective S)
    (he : Small L f (S.comp T - 1)) : AffineEq L f g := by
  let D := S.comp T
  have hD : Transfer L f f D D := h.comp h.symm
  have hv : IsUnit D := (End.isUnit_iff D).mpr (hs.comp ht)
  have hh := hf.nilpotent hn (hD.minus_one he) he
  have : Finite (End K X) := end_finite
  obtain ⟨n,hp⟩ := unipotent_power (two_end_unit ho) hh
  let R := LinearEquiv.ofBijective (D^n) ((End.isUnit_iff _).mp (hv.pow n))
  apply compare_forms hd R (LinearEquiv.ofBijective T ht)
  intro W _ _ x y
  change polar f (post (D^n) x) (post (D^n) y) = polar g (post T x) (post T y)
  rw [(hD.pow n).act,← post_mul,← sq,show (D^n)^2=D from hp,h.act x]
  rfl

theorem MatchAt.odd {x : States L} {a b : Code K I}
    (h : MatchAt x a b) (hd : ScalarDetection L) (ho : (2 : K) ≠ 0)
    (ha : Nonlinear L a) : code L a = code L b := by
  obtain ⟨c,d,e,t,_,he,hp,hk⟩ := h
  obtain ⟨hs,_⟩ := blocks_small e he hk.2
  have hh : Small L a.phase ((mainBlock e.symm).comp (mainBlock e)-1) := by
    rw [← blocks_id e,sub_add_cancel_right]
    exact (hs.comp (otherBlock e)).neg
  rw [code_eq]
  exact (unipotent_match hd ho ha.1 ha.2 (blocks_main e he) hp hk hh).trans (translated_eq ..)


end
end PhasePrices.Parity
