module
public import PriceParity.Cycle

@[expose] public section

/-!
# Removing the copy index from a match

For a fixed background z label each factor by its actual doubled class
in z. A bijection of m-fold lists preserving these labels yields a
single-copy bijection preserving them, by cancellation of cardinalities
on each fiber. The new pairs need not be edges in the original matching.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {A B C : Type*} {m : ℕ}

def mult_fiber (m : ℕ) (f : A → C) (c : C) :
    {p : Fin m × A // f p.2 = c} ≃ Fin m × {a // f a = c} where
  toFun p := (p.1.1,⟨p.1.2,p.2⟩)
  invFun p := ⟨(p.1,p.2.1),p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fiber_eq (f : A → C) (g : B → C) (e : A ≃ B) (he : ∀ a, f a = g (e a)) (c : C) :
    {a // f a = c} ≃ {b // g b = c} where
  toFun a := ⟨e a,(he a).symm.trans a.2⟩
  invFun b := ⟨e.symm b,(he _).trans (by rw [e.apply_symm_apply]; exact b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)

theorem remove_copies [Fintype A] [Fintype B] (hm : 0 < m) (f : A → C) (g : B → C)
    (e : (Fin m × A) ≃ (Fin m × B)) (he : ∀ p, f p.2 = g (e p).2) :
    ∃ r : A ≃ B, ∀ a, f a = g (r a) := by
  classical
  let r (c : C) : {a // f a = c} ≃ {b // g b = c} := by
    let s := fiber_eq (fun p : Fin m × A => f p.2) (fun p : Fin m × B => g p.2) e he c
    have hc := Fintype.card_congr (((mult_fiber m f c).symm.trans s).trans (mult_fiber m g c))
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at hc
    exact Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left hm hc)
  refine ⟨((Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight r)).trans (Equiv.sigmaFiberEquiv g),fun a => ?_⟩
  exact (r (f a) ⟨a,rfl⟩).property.symm

variable {M : Type*} [AddCommMonoid M] {x y z : M}

lemma add_context {v w : M} (h : x+z=y+z) (k : v+z=w+z) :
    x+v+z = y+w+z := by
  rw [add_assoc,k,add_left_comm,h,add_left_comm,add_assoc]

lemma sum_context (s : Finset A) (f g : A → M) (h : ∀ a, f a + z = g a + z) :
    (∑ a ∈ s, f a) + z = (∑ a ∈ s, g a) + z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact add_context (h a) ih

theorem matched_context [Fintype A] [Fintype B] (hm : 0 < m) (f : A → M) (g : B → M)
    (e : (Fin m × A) ≃ (Fin m × B)) (h : ∀ p, f p.2 + z = g (e p).2 + z) :
    (∑ a, f a) + z = (∑ b, g b) + z := by
  obtain ⟨r,hr⟩ := remove_copies hm (fun a => f a+z) (fun b => g b+z) e h
  rw [← Equiv.sum_comp r g]
  exact sum_context _ _ _ hr


end
end PhasePrices.Parity
