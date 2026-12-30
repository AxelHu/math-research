module
public import CommutingLifts.Replacement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Conjugation-invariant refinements with values in an abelian group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- Values on the residue field of an additive character and of the
Teichmüller restriction of a length-two character. -/
structure TraceData (k M : Type*) [Field k] [CommGroup M] where
  psi : k → M
  tau : k → M
  psi_add : ∀ x y, psi (x+y) = psi x * psi y
  psi_sq : ∀ x, psi (x^2) = psi x
  tau_add : ∀ x y, tau (x+y) = tau x * tau y * psi (x*y)

variable {μ : Type*} [CommGroup μ] (χ : TraceData K μ)

omit [CharP K 2] in
lemma psi_zero : χ.psi 0 = 1 := by
  have he := χ.psi_add 0 0
  rw [zero_add] at he
  exact (mul_eq_left.mp he.symm)

omit [CharP K 2] in
lemma tau_zero : χ.tau 0 = 1 := by
  have he := χ.tau_add 0 0
  rw [zero_add,zero_mul,psi_zero,mul_one] at he
  exact (mul_eq_left.mp he.symm)

lemma psi_pair (x : K) : χ.psi x * χ.psi x = 1 := by
  rw [← χ.psi_add,CharTwo.add_self_eq_zero,psi_zero]

def rho (χ : TraceData K μ) (X : Matrix I I K) := χ.tau (trace X) * χ.psi (e X)

theorem rho_add (X Y : Matrix I I K) :
    rho χ (X+Y) = rho χ X * rho χ Y * χ.psi (trace (X*Y)) := by
  rw [rho,rho,rho,e_add,q_swap,trace_add,χ.tau_add,χ.psi_add,χ.psi_add,χ.psi_add]
  calc
    _ = (χ.psi (trace X * trace Y) * χ.psi (trace X * trace Y)) *
       ((χ.tau (trace X) * χ.psi (e X) * (χ.tau (trace Y) * χ.psi (e Y))) *
         χ.psi (trace (X * Y))) := by ac_rfl
    _ = _ := by rw [psi_pair,one_mul]

theorem rho_act (G : (Matrix I I K)ˣ) (X : Matrix I I K) :
    rho χ (act G X) = rho χ X := by
  rw [rho,rho,e_act,act,trace_mul_cycle,Units.mul_inv,one_mul]

lemma L_pow_pos (X : Matrix I I K) (n : ℕ) : L (X^(n+1)) = L X ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ X (n+1),L_mul,ih,pow_succ (L X) (n+1)]

lemma L_nilpotent {X : Matrix I I K} (hn : IsNilpotent X) : IsNilpotent (L X) := by
  obtain ⟨n,h⟩ := hn
  refine ⟨n+1,?_⟩
  rw [← L_pow_pos,pow_succ,h,zero_mul]
  ext
  simp [L,mix]

lemma rho_nilpotent {X : Matrix I I K} (hn : IsNilpotent X) : rho χ X = 1 := by
  have ht : trace X = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have he : e X = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent (L_nilpotent hn)).eq_zero
  rw [rho,ht,he,tau_zero,psi_zero,mul_one]

end Multiplier

end
end CommutingLifts
