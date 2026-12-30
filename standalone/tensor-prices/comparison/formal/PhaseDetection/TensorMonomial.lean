module

public import PhaseDetection.TensorContraction
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

/-!
# Monomial local changes of basis

A bijection of the input labels, compatible with a bijection at each
party and a product of unit-modulus corrections, gives an actual
conversion by square matrices with orthonormal columns.
-/

open Finset
open scoped Classical ComplexConjugate
namespace PhaseDetection.Tensor

variable {P A X : Type*}

noncomputable def monomial (e : P → A ≃ A) (w : P → A → ℂ) : Matrices P A :=
  fun j z a => if z = e j a then w j a else 0

theorem unitary_monomial [Fintype A] (e : P → A ≃ A) (w : P → A → ℂ)
    (hw : ∀ j a, ‖w j a‖ = 1) : Unitary (monomial e w) := by
  intro j a b
  by_cases h : b = a
  · subst b
    simp [monomial, Complex.mul_conj, ← Complex.sq_norm, hw]
  · simp [monomial, h, Ne.symm h]

variable [Fintype P] [Fintype X] [Fintype A]

theorem converts_of_monomial (read : P → X → A) (f g : X → ℂ)
    (σ : X ≃ X) (e : P → A ≃ A) (w : P → A → ℂ)
    (hw : ∀ j a, ‖w j a‖ = 1) (hread : ∀ j x, read j (σ x) = e j (read j x))
    (hweight : ∀ x, f x * ∏ j, w j (read j x) = g (σ x)) :
    Converts read f g := by
  refine ⟨monomial e w, unitary_monomial e w hw, ?_⟩
  funext z
  unfold expand
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  rw [← hweight]
  simp only [monomial, identity, hread, prod_ite_zero, prod_const_one, mul_ite, mul_one,
    mul_zero]

end PhaseDetection.Tensor
