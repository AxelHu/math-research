module
public import PriceParity.Central

@[expose] public section

/-!
# Transfers between phase factors

Small maps have image in central directions. A transfer is a
pair of maps adjoint for the two possibly nonlinear polarizations.
These definitions do not assume that a map determines its adjoint.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

structure Small (L : J → I → K) (g : Phase I Y) (T : X →ₗ[K] Y) : Prop where
  act : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x : Route L W X), Central g (post T x)

structure Transfer (L : J → I → K) (f : Phase I X) (g : Phase I Y)
    (T : X →ₗ[K] Y) (S : Y →ₗ[K] X) : Prop where
  act : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x : Route L W X) (y : Route L W Y),
    polar g (post T x) y = polar f x (post S y)

variable {f : Phase I X} {g : Phase I Y} {h : Phase I Z}
    {T : X →ₗ[K] Y} {S : Y →ₗ[K] X} {A B : End K X}

lemma Small.add {D : X →ₗ[K] Y} (ht : Small L g T) (hd : Small L g D) :
    Small L g (T+D) := by
  constructor
  intro W _ _ x
  rw [post_add]
  exact (ht.act x).add (hd.act x)

lemma Small.comp (ht : Small L g T) (D : Z →ₗ[K] X) :
    Small L g (T.comp D) :=
  ⟨fun x => ht.act (post D x)⟩

lemma Small.pow (ha : Small L f A) (k : ℕ) (hk : 0 < k) :
    Small L f (A ^ k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ']
  exact ha.comp (A ^ k)

lemma Transfer.symm (h : Transfer L f g T S) : Transfer L g f S T := by
  constructor
  intro W _ _ y x
  rw [polar_symm,← h.act x y,polar_symm]

lemma Transfer.comp {D : Y →ₗ[K] Z} {R : Z →ₗ[K] Y}
    (h₁ : Transfer L f g T S) (h₂ : Transfer L g h D R) :
    Transfer L f h (D.comp T) (S.comp R) :=
  ⟨fun x y => (h₂.act (post T x) y).trans (h₁.act x (post R y))⟩

lemma Transfer.add {D : X →ₗ[K] Y} {R : Y →ₗ[K] X}
    (h₁ : Transfer L f g T S) (h₂ : Transfer L f g D R)
    (hd : Small L g D) (hr : Small L f R) :
    Transfer L f g (T+D) (S+R) := by
  constructor
  intro W _ _ x y
  rw [post_add,post_add,hd.act x,(hr.act y).right,h₁.act x y,h₂.act x y]

lemma Transfer.pow (h : Transfer L f f A B) (k : ℕ) :
    Transfer L f f (A ^ k) (B ^ k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; constructor; intro W _ _ x y; rfl
  | succ k ih => rw [pow_succ,pow_succ']; exact h.comp ih

lemma Transfer.product (h : Transfer L f f A B) : Transfer L f f (A*B) (A*B) :=
  h.symm.comp h

lemma Transfer.sum (h : Transfer L f f A B) (ha : Small L f A) (hb : Small L f B) :
    Transfer L f f (A+B) (A+B) := by
  have e := h.add h.symm hb ha
  rw [add_comm B A] at e
  exact e

end
end PhasePrices.Parity
