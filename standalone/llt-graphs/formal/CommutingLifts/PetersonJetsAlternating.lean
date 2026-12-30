module
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Alternating tensors at the five-factor obstruction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Seven

open TensorProduct

variable {S : Type*} [CommRing S] [Algebra ℚ S]

def alt (a b : S) : S ⊗[ℚ] S :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

def deriv (c : S) : S ⊗[ℚ] S →ₗ[ℚ] S ⊗[ℚ] S :=
  TensorProduct.map (LinearMap.mulLeft ℚ c) LinearMap.id +
    TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ c)

theorem deriv_alt (c a b : S) :
    deriv c (alt a b) = alt (c * a) b + alt a (c * b) := by
  simp [deriv, alt]
  abel

def witness (p q : S) : Fin 4 → S ⊗[ℚ] S :=
  ![-alt p (p ^ 4) + (3 : ℚ) • alt q (p * q) + alt (p ^ 2) (p ^ 3),
    alt q (p ^ 4) + alt (p ^ 3) (p * q),
    alt (p ^ 3) (p ^ 4),
    alt (p * q) (p ^ 4)]

theorem alternating (p q : S) (i : Fin 4) :
    TensorProduct.comm ℚ S S (witness p q i) = -witness p q i := by
  fin_cases i <;> simp [witness, alt] <;> module

theorem killed_P (p q : S) (hp : p ^ 5 = 0) (hpq : p ^ 2 * q = 0) (i : Fin 4) :
    deriv p (witness p q i) = 0 := by
  have h : p * (p * q) = 0 := by rw [← mul_assoc, ← sq, hpq]
  have hp₁ : p * p = p ^ 2 := (sq p).symm
  have hp₂ : p * p ^ 2 = p ^ 3 := by ring
  have hp₃ : p * p ^ 3 = p ^ 4 := by ring
  have hp₄ : p * p ^ 4 = 0 := by rw [← hp]; ring
  fin_cases i <;> simp [witness, deriv_alt, hp₁, hp₂, hp₃, hp₄, h] <;>
    simp [alt]

theorem killed_Q (p q : S) (hp : p ^ 5 = 0) (hpq : p ^ 2 * q = 0)
    (hq : q * q = (-1 / 3 : ℚ) • p ^ 4) (i : Fin 4) :
    deriv q (witness p q i) = 0 := by
  have h : q * (p * q) = 0 := by
    rw [mul_left_comm, hq, mul_smul_comm, show p * p ^ 4 = p ^ 5 by ring, hp, smul_zero]
  have hq₁ : q * p = p * q := mul_comm q p
  have hq₂ : q * p ^ 2 = 0 := by rw [mul_comm, hpq]
  have hq₃ : q * p ^ 3 = 0 := by rw [pow_succ, ← mul_assoc, hq₂, zero_mul]
  have hq₄ : q * p ^ 4 = 0 := by rw [pow_succ, ← mul_assoc, hq₃, zero_mul]
  fin_cases i <;> simp [witness, deriv_alt, hq₁, hq₂, hq₃, hq₄, h, hq] <;>
    simp [alt, ← smul_tmul', tmul_smul]
  module

end Seven

end PetersonJets

end
end CommutingLifts
