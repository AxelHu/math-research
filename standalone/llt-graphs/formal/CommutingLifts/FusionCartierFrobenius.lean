module
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Ring

/-!
# The span over powers of a single separating variable
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- A coefficient field E and one generator x. The multipliers are
arbitrary (n+1)-st powers. -/
inductive PowerSpan (E : Subfield K) (x : K) (n : ℕ) : K → Prop
  | atom (q c : K) (i : ℕ) (hc : c ∈ E) (hi : i ≤ n) :
      PowerSpan E x n (q^(n+1) * (c*x^i))
  | add {a b : K} : PowerSpan E x n a → PowerSpan E x n b → PowerSpan E x n (a+b)

namespace PowerSpan

variable {E : Subfield K} {x a b : K} {n : ℕ}

theorem monomial (q c : K) (i : ℕ) (hc : c ∈ E) :
    PowerSpan E x n (q^(n+1) * (c*x^i)) := by
  have hl : i % (n+1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have h := atom (E := E) (x := x) (q*x^(i/(n+1))) c _ hc hl
  rw [mul_pow, ← pow_mul, Nat.mul_comm (i/(n+1)), ← mul_assoc] at h
  convert h using 1
  conv_lhs =>
    rw [← Nat.mod_add_div i (n+1), pow_add]
  ring

theorem base (hc : a ∈ E) : PowerSpan E x n a := by
  simpa using atom (x := x) (n := n) 1 a 0 hc (Nat.zero_le _)

theorem mul (ha : PowerSpan E x n a) (hb : PowerSpan E x n b) :
    PowerSpan E x n (a*b) := by
  induction ha with
  | add _ _ ih ih' =>
    rw [add_mul]
    exact add ih ih'
  | atom q c i hc _ =>
    induction hb with
    | add _ _ ih ih' =>
      rw [mul_add]
      exact add ih ih'
    | atom r d j hd _ =>
      convert monomial (n := n) (x := x) (q*r) (c*d) (i+j) (E.mul_mem hc hd) using 1
      rw [mul_pow,pow_add]
      ring

theorem power (ha : PowerSpan E x n a) (k : ℕ) : PowerSpan E x n (a^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact base E.one_mem
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul ha

theorem inv (ha : PowerSpan E x n a) : PowerSpan E x n a⁻¹ := by
  by_cases h : a = 0
  · rw [h, inv_zero]
    exact base E.zero_mem
  have hu : PowerSpan E x n ((a⁻¹)^(n+1)) := by
    simpa using atom (n := n) (x := x) a⁻¹ 1 0 E.one_mem (Nat.zero_le _)
  convert hu.mul (ha.power n) using 1
  rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ h, one_pow, mul_one]

theorem of_closure (ha : a ∈ Subfield.closure (insert x (E : Set K))) :
    PowerSpan E x n a := by
  induction ha using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · simpa using monomial (x := y) (n := n) 1 1 1 E.one_mem
    exact base hy
  | one => exact base E.one_mem
  | add _ _ _ _ ha hb => exact ha.add hb
  | neg _ _ ha => simpa using (base (E.neg_mem E.one_mem)).mul ha
  | inv _ _ ha => exact ha.inv
  | mul _ _ _ _ ha hb => exact ha.mul hb

end PowerSpan

end FusionCartier

end
end CommutingLifts
