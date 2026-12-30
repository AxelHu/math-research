module
public import PriceImaginary.Lists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Matching and nonzero discrepancy of the affine lists
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine.Data

open Polynomial Roots Finset

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
  {D : K} {s k : ℕ} (d : Data K E D s k)

local notation "ι" => algebraMap K E

/-- Clear the rotation/reflection identity by the same denominator as
the affine witness. -/
private theorem clear_matching {A B γ r z u : E} (hB : B ≠ 0)
    (h : r / z + z * (A / B) ^ 2 = (u + r / u) * (A / B)) :
    γ * z * A ^ 2 + γ * (r / z) * B ^ 2 =
      (γ * u + γ * (r / u)) * (A * B) := by
  have hh := congrArg (· * B ^ 2) h
  rw [add_mul, div_pow, mul_assoc z, div_mul_cancel₀ _ (pow_ne_zero _ hB), mul_assoc _ (_ / B),
    sq B, ← mul_assoc (_ / B), div_mul_cancel₀ _ hB] at hh
  linear_combination γ * hh

variable [Fintype E]

theorem paired [DecidableEq E] :
    Paired readout d.permutation d.positive d.negative := by
  intro t z
  change (d.positive z).val.eval t = (d.negative (d.permutation t z)).val.eval t
  apply (ι).injective
  rw [← eval_map_apply, ← eval_map_apply, map_positive, map_negative, first]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, a, b]
  have h := matching_identity d.hr d.k_pos (reduce s (d.point t)) z
  change d.r / val z + val z * val (reduce s (d.point t)) ^ 2 =
    (val (d.permutation t z) + d.r / val (d.permutation t z)) * val (reduce s (d.point t)) at h
  rw [reduce_val, val_point, div_pow] at h
  rw [← d.square, show ι t ^ 2 - d.θ ^ 2 = (ι t + d.θ)*(ι t - d.θ) by ring,
    mul_pow, mul_comm 2 s, pow_mul, pow_mul]
  exact clear_matching (pow_ne_zero _ (d.minus_ne t)) h

omit [Fintype E] in
theorem linear_positive (z : GroupOf E k) :
    ι (coeffOne (d.positive z)) =
      (d.γ * d.θ ^ (2*s-1) * ((2*s : ℕ) : E)) * (val z + (-d.r) / val z) := by
  have hodd : Odd (2*s - 1) := ⟨s-1, by have := d.s_pos; omega⟩
  change ι ((d.positive z).val.coeff 1) = _
  rw [← coeff_map, d.map_positive, first, coeff_add, coeff_C_mul, coeff_C_mul,
    sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow, coeff_X_add_C_pow,
    hodd.neg_pow, Nat.choose_one_right, a, b, neg_div]
  ring

theorem detect :
    squares coeffOne d.positive ≠ squares coeffOne d.negative := by
  intro he
  have h₀ : ∀ z, coeffOne (d.negative z) = 0 :=
    fun z => line_linear_zero _ _ (d.negative_mem z)
  unfold squares at he
  simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at he
  have hh := congrArg ι he
  rw [map_sum, map_zero] at hh
  simp_rw [map_pow, linear_positive, mul_pow, ← mul_sum] at hh
  rw [← mul_pow, ← mul_pow] at hh
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero d.γ_ne (pow_ne_zero _ d.θ_ne)) d.e_ne))
    (nonzero_sum_squares d.hr d.rows (neg_ne_zero.mpr d.r_ne)) hh

end PhasePrices.Imaginary.Affine.Data
