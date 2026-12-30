module
public import CommutingLifts.FusionCartierAffine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weighted polynomial spans in two rationally straightened coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- Coefficients are in the field of the remaining variables. In all ranks
above one the weights are 2 and 1. Set u=1 and k=0 for the one-variable case. -/
inductive Weighted (E : Subfield K) (x u : K) (k d : ℕ) : K → Prop
  | term (c : K) (i j : ℕ) (hc : c ∈ E) (h : 2*i + k*j ≤ d) :
      Weighted E x u k d (c*x^i*u^j)
  | add {a b : K} : Weighted E x u k d a → Weighted E x u k d b → Weighted E x u k d (a+b)

namespace Weighted

variable {E : Subfield K} {x u a b : K} {k d e : ℕ}

theorem constant (ha : a ∈ E) : Weighted E x u k d a := by
  simpa using term (x := x) (u := u) (k := k) (d := d) a 0 0 ha (by simp)

theorem mul (ha : Weighted E x u k d a) (hb : Weighted E x u k e b) :
    Weighted E x u k (d+e) (a*b) := by
  induction ha with
  | add _ _ ih ih' =>
    rw [add_mul]
    exact add ih ih'
  | term c i j hc h =>
    induction hb with
    | add _ _ ih ih' =>
      rw [mul_add]
      exact add ih ih'
    | term z i' j' hz h' =>
      have htot : 2*(i+i') + k*(j+j') ≤ d+e := by
        rw [Nat.mul_add k]
        omega
      convert term (x := x) (u := u) _ _ _ (E.mul_mem hc hz) htot using 1
      rw [pow_add,pow_add]
      ring

theorem pow (ha : Weighted E x u k d a) (n : ℕ) :
    Weighted E x u k (n*d) (a^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact constant E.one_mem
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul ha

theorem product {I : Type*} (v : I → K) (hv : ∀ j, Weighted E x u k d (v j))
    (s : Finset I) : Weighted E x u k (s.card*d) (∏ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact constant E.one_mem
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, mul_comm (v i)]
    exact ih.mul (hv i)

end Weighted

def ResidueTop (C : K →+ K) (E : Subfield K) (x u : K) (n k : ℕ) : Prop :=
  ∀ (c : K), c ∈ E → ∀ i ≤ n, ∀ j ≤ n, C (c*x^i*u^j) ≠ 0 →
    C (c*x^i*u^j) ∈ E ∧ i = n ∧ k*j = k*n

theorem peel_powers {C : K →+ K} {n : ℕ} (hC : CartierLaw C n)
    (c x u : K) (i j : ℕ) :
    C (c*x^i*u^j) =
      C (c*x^(i%(n+1))*u^(j%(n+1))) * x^(i/(n+1)) * u^(j/(n+1)) := by
  let q := x^(i/(n+1))*u^(j/(n+1))
  have he : c*x^i*u^j = q^(n+1)*(c*x^(i%(n+1))*u^(j%(n+1))) := by
    unfold q
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (i/(n+1)), Nat.mul_comm (j/(n+1))]
    conv_lhs => rw [← Nat.mod_add_div i (n+1), ← Nat.mod_add_div j (n+1), pow_add, pow_add]
    ring
  rw [he,hC]
  unfold q
  ring

end FusionCartier

end
end CommutingLifts
