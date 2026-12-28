module
public import CommutingLifts.CollisionsRectBlock

/-!
# Separating the coefficients of disjoint alphabets exactly
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


def glue (p : Fin b →₀ ℕ) (q : Fin r →₀ ℕ) : Fin (b+r) →₀ ℕ :=
  p.mapDomain (Fin.castAdd r) + q.mapDomain (Fin.natAdd b)

@[simp] theorem glue_front (p : Fin b →₀ ℕ) (q : Fin r →₀ ℕ) (i : Fin b) :
    glue p q (Fin.castAdd r i) = p i := by
  have h : Fin.castAdd r i ∉ Set.range (@Fin.natAdd r b) := by
    rintro ⟨j,hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega
  rw [glue,_root_.add_apply,Finsupp.mapDomain_of_notMem_range _ _ h,add_zero]
  apply Finsupp.mapDomain_apply_of_injective
  intro i j he
  have hh := congrArg Fin.val he
  exact Fin.ext hh

@[simp] theorem glue_back (p : Fin b →₀ ℕ) (q : Fin r →₀ ℕ) (j : Fin r) :
    glue p q (Fin.natAdd b j) = q j := by
  have h : Fin.natAdd b j ∉ Set.range (@Fin.castAdd b r) := by
    rintro ⟨i,hi⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega
  rw [glue,_root_.add_apply,Finsupp.mapDomain_of_notMem_range _ _ h,zero_add]
  apply Finsupp.mapDomain_apply_of_injective
  intro i j he
  have := congrArg Fin.val he
  simp only [Fin.val_natAdd] at this
  exact Fin.ext (Nat.add_left_cancel this)

theorem glue_eq (p u : Fin b →₀ ℕ) (q v : Fin r →₀ ℕ) :
    glue p q = glue u v ↔ p = u ∧ q = v := by
  constructor
  · intro h
    exact ⟨Finsupp.ext fun i => by rw [← glue_front p q i,h,glue_front],
      Finsupp.ext fun j => by rw [← glue_back p q j,h,glue_back]⟩
  rintro ⟨rfl,rfl⟩
  rfl

def joint (P : MvPolynomial (Fin b) R) (Q : MvPolynomial (Fin r) R) :
    MvPolynomial (Fin (b+r)) R := rename (Fin.castAdd r) P * rename (Fin.natAdd b) Q

theorem joint_coeff (P : MvPolynomial (Fin b) R) (Q : MvPolynomial (Fin r) R)
    (p : Fin b →₀ ℕ) (q : Fin r →₀ ℕ) :
    (joint P Q).coeff (glue p q) = P.coeff p * Q.coeff q := by
  unfold joint
  induction P using MvPolynomial.induction_on' with
  | add P S hP hS =>
      simp only [map_add,add_mul,AddMonoidAlgebra.coeff_add,_root_.add_apply,hP,hS]
  | monomial u a =>
    induction Q using MvPolynomial.induction_on' with
    | add Q S hQ hS =>
        simp only [map_add,mul_add,AddMonoidAlgebra.coeff_add,_root_.add_apply,hQ,hS]
    | monomial v t =>
      rw [rename_monomial,rename_monomial,monomial_mul_monomial]
      change (monomial (glue u v) (a*t)).coeff (glue p q) = _
      simp only [coeff_monomial,glue_eq]
      split_ifs <;> simp_all

end Rect

end Collisions

end
end CommutingLifts
