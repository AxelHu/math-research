module
public import PriceParity.Diagonal

@[expose] public section

/-!
# Choosing a crossed copy without a matching theorem

If both copies went invertibly to the designated output, the polar
function of that output would be additive in its first argument.
The proof uses the full transfer on the sum of the two coordinate
directions. Hence the nonlinear factor cannot have two unit blocks.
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

def swapEnd (K X Z : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z] : ((X × Z) × Z) ≃ₗ[K] ((X × Z) × Z) where
  toFun u := ((u.1.1,u.2),u.1.2)
  invFun u := ((u.1.1,u.2),u.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (e : ((X × Z) × Z) ≃ₗ[K] (Y × Z))

def swapped := (swapEnd K X Z).trans e

lemma swapped_last (z : Route L U Z) :
    snd (post e.toLinearMap (pair (pair 0 z) 0)) = post (last (swapped e)) z := by
  apply Subtype.ext
  funext w i
  change (e ((pair (pair (0 : Route L U X) z) (0 : Route L U Z)).val w i)).2 = _
  rw [pair_at,pair_at]
  rfl

lemma post_onto {T : End K Z} (ht : IsUnit T) (z : Route L U Z) :
    ∃ x : Route L U Z, post T x = z := by
  let a := LinearEquiv.ofBijective T ((End.isUnit_iff _).mp ht)
  exact ⟨post a.symm.toLinearMap z,
    Subtype.ext (funext fun w => funext fun i => a.apply_symm_apply (z.val w i))⟩

end

variable (e : ((X × Z) × Z) ≃ₗ[K] (Y × Z))
    {f : Phase I X} {g : Phase I Y} {h : Phase I Z} {t : I → Y × Z}

lemma swap_comparison
    (he : cls L (together (together f h) h) = cls L (affine (together g h) e.toLinearMap t)) :
    cls L (together (together f h) h) =
      cls L (affine (together g h) (swapped e).toLinearMap t) := by
  let a := post (swapEnd K X Z).toLinearMap (identity L)
  have hh := pull he a
  have hu : val (together (together f h) h) a = cls L (together (together f h) h) := by
    rw [← val_id, val_together,val_together,val_together,val_together]
    exact add_right_comm _ _ _
  exact hu.symm.trans hh

lemma two_inputs (x y z : Route L U Z)
    (he : cls L (together (together f h) h) = cls L (affine (together g h) e.toLinearMap t)) :
    polar (translate h (fun i => (t i).2))
      (post (last e) x + post (last (swapped e)) y) z =
    polar (translate h (fun i => (t i).2)) (post (last e) x) z +
      polar (translate h (fun i => (t i).2)) (post (last (swapped e)) y) z := by
  let a : Route L U ((X × Z) × Z) := pair 0 x
  let b : Route L U ((X × Z) × Z) := pair (pair 0 y) 0
  have hs := input_last e (a+b) z he
  have h₁ := input_last e a z he
  have h₂ := input_last e b z he
  rw [map_add,snd_add,show snd (post e.toLinearMap a) = _ from last_post e x,
    show snd (post e.toLinearMap b) = _ from swapped_last e y] at hs
  rw [show snd (post e.toLinearMap a) = _ from last_post e x] at h₁
  rw [show snd (post e.toLinearMap b) = _ from swapped_last e y] at h₂
  rw [hs,h₁,h₂]
  simp only [a,b,polar_together,fst_add,snd_add,fst_pair,snd_pair,
    add_zero,zero_add,polar_zero]
  abel

theorem two_units
    (he : cls L (together (together f h) h) = cls L (affine (together g h) e.toLinearMap t))
    (ha : IsUnit (last e)) (hb : IsUnit (last (swapped e))) : Quadratic L h := by
  apply Small.unshift (t := fun i => (t i).2)
  constructor
  intro W _ _ u v z
  rw [post_one]
  obtain ⟨x,rfl⟩ := post_onto ha v
  obtain ⟨y,rfl⟩ := post_onto hb u
  exact two_inputs e x y z he

theorem cancel_repeated [Finite Z] (hs : NoSplit L h) (hn : ¬ Quadratic L h)
    (he : AffineEq L (together (together f h) h) (together g h)) :
    AffineEq L (together f h) g := by
  obtain ⟨a,t,ha⟩ := he
  by_cases h₁ : IsUnit (last a)
  · apply cancel_nonunit (swapped a) (swap_comparison a ha) hs hn
    exact fun h₂ => hn (two_units a ha h₁ h₂)
  exact cancel_nonunit a ha hs hn h₁

end
end PhasePrices.Parity
