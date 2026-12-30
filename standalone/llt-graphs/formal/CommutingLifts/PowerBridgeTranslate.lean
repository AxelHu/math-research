module
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring

/-!
# Coefficient cancellation after translating one indeterminate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Shift

open Polynomial

variable {R : Type*} [CommRing R]

theorem shift_eq {u v p : R} (h : u * p = v * p) (k : ℕ) :
    u^k * p = v^k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, mul_left_comm, h, mul_left_comm,
      mul_assoc]

/-- An annihilating linear polynomial forces a power of its leading coefficient
to kill the constant coefficient of the other factor, over any commutative ring. -/
theorem leading (a b : R) (p : R[X]) (h : (C a + C b * X) * p = 0) :
    b^(p.natDegree+1) * p.coeff 0 = 0 := by
  have e : C b * X * p = C (-a) * p := by
    rw [map_neg, neg_mul]
    rw [add_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  let k := p.natDegree+1
  have hh := congrArg (fun q : R[X] => q.coeff (0+k)) (shift_eq e k)
  simp only [mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul] at hh
  have hhigh : p.coeff (0 + k) = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [k]; omega)
  rw [hhigh, mul_zero] at hh
  exact hh

theorem force (J : Ideal R) (t : R →+* R[X])
    (h0 : ∀ p, (t p).coeff 0 = p)
    (hj : ∀ p ∈ J, (t p).map (Ideal.Quotient.mk J) = 0)
    (a b p : R) (ha : t a = C a + C b * X) (hp : a*p ∈ J) :
    ∃ n : ℕ, b^n * p ∈ J := by
  let q := Ideal.Quotient.mk J
  have e := hj _ hp
  rw [map_mul, ha, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_C, map_X] at e
  have he := leading (q a) (q b) ((t p).map q) e
  rw [coeff_map, h0] at he
  refine ⟨((t p).map q).natDegree + 1, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow]
  exact he

theorem force_power (J : Ideal R) (a b : R)
    (h : ∀ c, a*c ∈ J → ∃ n : ℕ, b^n * c ∈ J)
    (k : ℕ) (p : R) (hp : a^k * p ∈ J) :
    ∃ n : ℕ, b^n * p ∈ J := by
  induction k generalizing p with
  | zero => exact ⟨0, by simpa using hp⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hp
    obtain ⟨t, ht⟩ := h _ hp
    rw [mul_left_comm] at ht
    obtain ⟨s, hs⟩ := ih _ ht
    exact ⟨s+t, by rw [pow_add, mul_assoc]; exact hs⟩

end Shift

end PowerBridge

end
end CommutingLifts
