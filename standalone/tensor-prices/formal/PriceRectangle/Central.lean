module

public import PriceRectangle.Mixed

/-! Independent maps agreeing on the two mixed slots induce the same
map on the third-difference quotient. This argument works in every
characteristic. The difference of the maps has central image. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y}
  {P Q : X →ₗ[K] Y} {E F : X ≃ₗ[K] Y} {b : I → Y}

omit [Fintype J] [Nonempty J] in
theorem post_inverse (P : X ≃ₗ[K] Y) (x : Route L U Y) :
    post P.toLinearMap (post P.symm.toLinearMap x) = x :=
  Subtype.ext (funext fun w => funext fun i => P.apply_symm_apply (x.val w i))

omit [Fintype J] [Nonempty J] in
theorem inverse_post (P : X ≃ₗ[K] Y) (x : Route L U X) :
    post P.symm.toLinearMap (post P.toLinearMap x) = x :=
  Subtype.ext (funext fun w => funext fun i => P.symm_apply_apply (x.val w i))

theorem Independent.reverse (h : Independent L f g E.toLinearMap F.toLinearMap) :
    Independent L g f E.symm.toLinearMap F.symm.toLinearMap := by
  intro W _ _ x y
  rw [h,post_inverse,post_inverse]

/-- Splitting an increment on either side gives the same third difference. -/
theorem Independent.move (h : Independent L f g P Q) (x t y : Route L U X) :
    cubic g (post P t) (post P x) (post Q y) =
      cubic g (post Q t) (post P x) (post Q y) := by
  calc
    _ = cubic f t x y := by rw [cubic,cubic,h,h,h,map_add]
    _ = cubic f y t x := by rw [cubic_rotate f y t x]
    _ = cubic g (post Q y) (post Q t) (post P x) := by
      rw [cubic,cubic,polar_symm f (y+t),polar_symm f y,polar_symm f t,
        polar_symm g (post Q y + post Q t),polar_symm g (post Q y),polar_symm g (post Q t)]
      rw [h,h,h,map_add]
    _ = _ := cubic_rotate ..

/-- The equality at arbitrary first increments also supplies the
translated equality. Subtracting directions at zero alone would not
be justified for a nonlinear phase. -/
theorem central_sub {u v : Route L U Y} (h : ∀ x y, cubic g u x y = cubic g v x y) :
    Central g (u-v) := by
  intro x y
  have he (w : Route L U Y) :
      polar g (w + (u-v)) y - polar g w y = polar g u y - polar g v y := by
    have h' := h (w-v) y
    rw [cubic,cubic,show u+(w-v) = w+(u-v) by abel,add_sub_cancel] at h'
    rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_left_inj,sub_eq_sub_iff_add_eq_add] at h'
    rwa [sub_eq_sub_iff_add_eq_add,add_comm (polar g u y)]
  have hz := he 0
  rw [zero_add,polar_zero,sub_zero] at hz
  rw [hz]
  exact sub_eq_iff_eq_add'.mp (he x)

theorem Independent.small (h : Independent L f g E.toLinearMap F.toLinearMap) :
    Small L g (E.toLinearMap - F.toLinearMap) := by
  constructor
  intro W _ _ t
  rw [post_sub]
  apply central_sub
  intro u v
  simpa only [post_inverse] using h.move (post E.symm.toLinearMap u) t (post F.symm.toLinearMap v)

theorem correction_small (h : Correction L (record f g E.toLinearMap F.toLinearMap b)) :
    Small L g (E.toLinearMap - F.toLinearMap) := by
  have he : Independent L f (translate g b) E.toLinearMap F.toLinearMap :=
    correction_iff_independent.mp h
  exact he.small.unshift

end PhasePrices.Rectangle
