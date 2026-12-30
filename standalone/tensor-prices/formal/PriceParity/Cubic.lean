module
public import PriceParity.Factor

@[expose] public section

/-!
# A transfer dichotomy without taking a quotient

The third difference of a transferred direction can be transferred
back with TS applied to just one of the other directions. Iteration
forces both maps to have central image whenever ST is nilpotent.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def cubic (f : Phase I X) (x y z : Route L U X) : Values L U :=
  polar f (x+y) z - (polar f x z + polar f y z)

variable {f : Phase I X} {g : Phase I Y} {x y z : Route L U X}
    {T : X →ₗ[K] Y} {S : Y →ₗ[K] X}

lemma cubic_swap (f : Phase I X) (x y z : Route L U X) :
    cubic f x y z = cubic f y x z := by
  rw [cubic,cubic,add_comm x y,add_comm (polar f x z)]

lemma cubic_rotate (f : Phase I X) (x y z : Route L U X) :
    cubic f x y z = cubic f y z x := by
  simp only [cubic,polar,add_assoc]
  rw [add_comm y x,add_comm z x,add_left_comm y x z]
  abel

lemma cubic_zero (f : Phase I X) (x y : Route L U X) : cubic f x y 0 = 0 := by
  simp [cubic,polar_zero_right]

lemma central_iff {x : Route L U X} : Central f x ↔ ∀ y z, cubic f x y z = 0 := by
  constructor
  · intro hx y z
    rw [cubic_swap,cubic,hx y z,sub_self]
  intro hx y z
  have h := hx y z
  rwa [cubic_swap,cubic,sub_eq_zero] at h

lemma Transfer.cubic_right (h : Transfer L f g T S) (x : Route L U X) (y z : Route L U Y) :
    cubic g y z (post T x) = cubic f (post S y) (post S z) x := by
  simp only [cubic,← h.symm.act,map_add]

lemma Transfer.cubic_first (h : Transfer L f g T S) (x : Route L U X) (y z : Route L U Y) :
    cubic g (post T x) y z = cubic f x (post S y) (post S z) := by
  rw [cubic_rotate,h.cubic_right,cubic_rotate f x]

lemma Transfer.repeat_last (h : Transfer L f g T S) (x : Route L U X)
    (y z : Route L U Y) (k : ℕ) :
    cubic g (post T x) y z = cubic g (post T x) y (post (T.comp S ^ k) z) := by
  induction k with
  | zero => rw [pow_zero,post_one]
  | succ k ih =>
    conv_lhs =>
      rw [ih,h.cubic_first,cubic_swap,h.symm.cubic_first,cubic_swap]
    rw [pow_succ',post_mul,post_comp]

lemma Transfer.nil_small (h : Transfer L f g T S) (h₀ : IsNilpotent (T.comp S)) :
    Small L g T := by
  obtain ⟨k,hk⟩ := h₀
  constructor
  intro W _ _ x
  apply central_iff.mpr
  intro y z
  rw [h.repeat_last x y z k,hk,post_zero,cubic_zero]

lemma Transfer.nil_both (h : Transfer L f g T S) (h₀ : IsNilpotent (S.comp T)) :
    Small L g T ∧ Small L f S := by
  refine ⟨h.nil_small ?_,h.symm.nil_small h₀⟩
  obtain ⟨k,hk⟩ := h₀
  have he (j : ℕ) (x : Y) :
      ((T.comp S) ^ (j+1)) x = T (((S.comp T) ^ j) (S x)) := by
    induction j with
    | zero => rw [pow_one,pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ' (T.comp S),mul_apply_eq_comp,ih,pow_succ',mul_apply_eq_comp]
      rfl
  exact ⟨k+1,LinearMap.ext fun x => by rw [he,hk,LinearMap.zero_apply,map_zero]; rfl⟩

theorem Transfer.dichotomy [Finite X] (h : Transfer L f g T S) (hf : NoSplit L f) :
    IsUnit (S.comp T) ∨ Small L g T ∧ Small L f S := by
  have : Finite (End K X) := end_finite
  obtain ⟨k,hk,he⟩ := idempotent_power (S.comp T)
  rcases hf.projection ((h.comp h.symm).pow k) he with h0|h1
  · exact Or.inr (h.nil_both ⟨k,h0⟩)
  left
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨⟨S.comp T,(S.comp T)^m,(pow_succ' _ _).symm.trans h1,
    (pow_succ _ _).symm.trans h1⟩,rfl⟩

end
end PhasePrices.Parity
