import FibreEntropy.Conditional
import Mathlib.Data.Fintype.BigOperators

/-!
# Stable decoding on a division grid

A pair of records with the same letters can lose at most the width of
one cell per unit of coefficient mass. The calculation allows a separate
real shadowing error for each recorded point.
-/

open Finset TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {J : Type*} [Fintype J]

def project (c : J → ℤ) (z : J → ℝ) : ℝ := ∑ j, (c j : ℝ) * z j

def weight (c : J → ℤ) : ℝ := ∑ j, |(c j : ℝ)|

theorem unique_grid {m : ℕ} (hm : 0 < m) {z z' : ℝ}
    (hz : IntegralReal (m*z)) (hz' : IntegralReal (m*z'))
    (k : ℤ) (ht : m * |z-z'-k| < 1) :
    Int.fract z = Int.fract z' := by
  have hi : IntegralReal (m * (z-z'-k)) := by
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hz'
    refine ⟨a-b-(m : ℤ)*k, ?_⟩
    rw [mul_sub, mul_sub, ha, hb]
    push_cast
    rfl
  have he := hi.eq_zero (by rw [abs_mul, Nat.abs_cast]; exact ht)
  have hh := (mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr hm.ne')
  exact Int.fract_eq_fract.mpr ⟨k, sub_eq_zero.mp hh⟩

theorem pair_error {L : ℕ} (hL : 0 < L) {δ x y x' y' : ℝ}
    (hs : |x-y| ≤ δ) (hs' : |x'-y'| ≤ δ)
    (hc : cell L x = cell L x') :
    |y-y'-((⌊x⌋-⌊x'⌋ : ℤ) : ℝ)| ≤ 2*δ+1/L := by
  have he := digit_error (cell_eq.mp hc)
  have he' : |Int.fract x - Int.fract x'| ≤ 1/(L : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact he.le)
  rw [abs_le] at hs hs' he' ⊢
  rw [Int.cast_sub]
  unfold Int.fract at he'
  constructor <;> linarith

theorem decode_projection {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    {δ : ℝ} {x y x' y' : J → ℝ} {c : J → ℤ}
    (hz : IntegralReal (m * project c y)) (hz' : IntegralReal (m * project c y'))
    (hs : ∀ j, |x j-y j| ≤ δ) (hs' : ∀ j, |x' j-y' j| ≤ δ)
    (hc : ∀ j, cell L (x j) = cell L (x' j))
    (ht : m * (weight c * (2*δ+1/L)) < 1) :
    Int.fract (project c y) = Int.fract (project c y') := by
  let k : J → ℤ := fun j => ⌊x j⌋-⌊x' j⌋
  apply unique_grid hm hz hz' (∑ j, c j*k j)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ht
  unfold project weight
  rw [Int.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [Int.cast_mul, ← mul_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (pair_error hL (hs j) (hs' j) (hc j)) (abs_nonneg _)

end
end SparseReturns
