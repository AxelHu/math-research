module
public import PriceParity.Solve

@[expose] public section

/-!
# Cancellation of a crossed match

The only crossing hypothesis is that both diagonal blocks land in
the central directions of the common nonlinear factor. Transfer,
invertibility and the final cancellation of local corrections are
deduced from the supplied affine phase identity.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

lemma polar_pull {f g : Phase I X} (h : cls L f = cls L g)
    (x y : Route L U X) : polar f x y = polar g x y := by
  rw [polar,polar,pull h,pull h,pull h]

lemma polar_affine (g : Phase I Y) (T : X →ₗ[K] Y) (t : I → Y) (x y : Route L U X) :
    polar (affine g T t) x y =
      polar g (post T x + fixed L t) (post T y) - polar g (fixed L t) (post T y) := by
  have ht : val g (fixed L t : Route L U Y) = 0 := val_const (identity L) (g t)
  simp only [polar,val_affine,map_add,ht,add_right_comm (post T x) (post T y) (fixed L t),
    add_comm (post T y) (fixed L t)]
  abel

variable (e : (X × Z) ≃ₗ[K] (Y × Z))
    {f : Phase I X} {g : Phase I Y} {h : Phase I Z} {t : I → Y × Z}

omit [Fintype J] [Nonempty J] in
lemma last_post (z : Route L U Z) :
    snd (post e.toLinearMap (pair 0 z)) = post (last e) z := by
  apply Subtype.ext
  funext w i
  change (e ((pair (0 : Route L U X) z).val w i)).2 = _
  rw [pair_at]
  rfl

omit [Fintype J] [Nonempty J] in
lemma post_inv (x : Route L U (Y × Z)) :
    post e.toLinearMap (post e.symm.toLinearMap x) = x :=
  Subtype.ext (funext fun w => funext fun i => e.apply_symm_apply (x.val w i))

theorem crossed_transfer
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t))
    (ha : Small L h (last e)) : Transfer L h h (last e) (last e.symm) := by
  constructor
  intro W _ _ x y
  have hr := polar_pull he (pair 0 x)
    (post e.symm.toLinearMap (pair 0 y))
  rw [polar_together,fst_pair,snd_pair,polar_zero,zero_add,last_post,polar_affine,
    post_inv,polar_together,polar_together,fst_pair,snd_pair,polar_zero_right,
    polar_zero_right,zero_add,zero_add,snd_add,last_post] at hr
  rw [add_comm (post (last e) x),ha.act x,add_sub_cancel_left] at hr
  exact hr.symm

theorem cancel_feedback
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t))
    (ha : IsUnit (1 - last e)) (hb : IsUnit (1 - last e.symm)) :
    AffineEq L f g := by
  let x := identity (X := X) L
  let z := post (solveMap e ha).toLinearMap
    (post (enter e) x + fixed L (fun i => (t i).2))
  let b : I → Y := fun i => offset e ha (t i)
  let y := post (close e ha hb).toLinearMap x + fixed L b
  have hy : post e.toLinearMap (pair x z) + fixed L t = pair y z := by
    apply Subtype.ext
    funext w i
    change e ((pair x z).val w i) + t i = _
    rw [pair_at,pair_at]
    exact close_eq e ha hb (w i) (t i)
  have hr := pull he (pair x z)
  rw [val_pair,val_affine,hy,val_pair] at hr
  exact ⟨close e ha hb,b,add_right_cancel hr⟩

theorem cancel_crossed [Finite Z]
    (he : cls L (together f h) = cls L (affine (together g h) e.toLinearMap t))
    (hs : NoSplit L h) (hn : ¬ Quadratic L h)
    (ha : Small L h (last e)) (hb : Small L h (last e.symm)) :
    AffineEq L f g := by
  obtain ⟨hu,hv⟩ := hs.feedback hn (crossed_transfer e he ha) ha hb
  exact cancel_feedback e he hu hv

end
end PhasePrices.Parity
