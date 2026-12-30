module
public import CommutingLifts.OrbitalWebWeights
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# A companion identity with coefficients in a noncommutative ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Factor

open MulOpposite
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- In ascending powers of a central variable, multiply on the right by z-a. -/
def push (a : R) (g : ℕ → R) : ℕ → R
  | 0 => -(g 0 * a)
  | i+1 => g i - g (i+1) * a

/-- For [a, b, c], these are the coefficients of (z-c)(z-b)(z-a). -/
def coeff : List R → ℕ → R
  | [] => fun i => if i = 0 then 1 else 0
  | a::as => push a (coeff as)

theorem above (as : List R) {i : ℕ} (h : as.length < i) : coeff as i = 0 := by
  induction as generalizing i with
  | nil => simp [coeff, show i ≠ 0 by omega]
  | cons a as ih =>
    rw [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i => simp [coeff, push, ih (i := i) (by omega), ih (i := i+1) (by omega)]

theorem monic (as : List R) : coeff as as.length = 1 := by
  induction as with
  | nil => simp [coeff]
  | cons a as ih =>
    simp [coeff, push, above as (i := as.length+1) (by omega), ih]

variable (X : Module.End Rᵐᵒᵖ M) (u : M)

def evaluate (n : ℕ) (g : ℕ → R) : M :=
  ∑ i ∈ range (n+1), op (g i) • (X^i) u

theorem right (n : ℕ) (g : ℕ → R) (a : R) (h : g (n+1) = 0) :
    evaluate X u (n+1) (push a g) =
      X (evaluate X u n g) - op a • evaluate X u n g := by
  unfold evaluate
  rw [sum_range_succ', map_sum, Finset.smul_sum]
  simp only [push, op_sub, op_mul, op_neg, neg_smul, sub_smul, mul_smul,
    pow_zero, one_apply_eq_self, map_smul, pow_succ', mul_apply_eq_comp]
  rw [sum_sub_distrib]
  have aux :
      (∑ i ∈ range (n+1), op a • op (g (i+1)) • X ((X^i) u)) +
      op a • op (g 0) • u =
      ∑ i ∈ range (n+1), op a • op (g i) • (X^i) u := by
    have e := sum_range_succ' (fun i => op a • op (g i) • (X^i) u) (n+1)
    rw [sum_range_succ (n := n+1)] at e
    simpa only [h, op_zero, zero_smul, smul_zero, add_zero, pow_zero, one_apply_eq_self,
      pow_succ', mul_apply_eq_comp] using e.symm
  rw [← aux]
  abel

def chain (u : M) : List R → M
  | [] => u
  | a::as => X (chain u as) - op a • chain u as

theorem expand (as : List R) :
    evaluate X u as.length (coeff as) = chain X u as := by
  induction as with
  | nil => simp [evaluate, coeff, chain]
  | cons a as ih =>
    rw [List.length_cons, coeff, right _ _ _ _ _ (above as (by omega)), ih, chain]

/-- The block companion identity after projecting to the generating last
block. Annihilation of this block is enough for a cyclic matrix. -/
theorem criterion (as : List R) (hzero : chain X u as = 0)
    (hind : ∀ g : ℕ → R,
        (∑ i ∈ range as.length, op (g i) • (X^i) u) = 0 →
        ∀ i < as.length, g i = 0) :
    (X^as.length) u = 0 ↔ ∀ i < as.length, coeff as i = 0 := by
  have h := expand X u as
  unfold evaluate at h
  rw [sum_range_succ, monic, op_one, one_smul, hzero] at h
  constructor
  · intro hu
    rw [hu, add_zero] at h
    exact hind (coeff as) h
  · intro hc
    have he : ∑ i ∈ range as.length, op (coeff as i) • (X^i) u = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [hc i (mem_range.mp hi)]
    rwa [he, zero_add] at h

end Factor

end OrbitalWeb

end
end CommutingLifts
