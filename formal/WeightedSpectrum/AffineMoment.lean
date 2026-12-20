import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary moment comparisons for the low order 1/17. The output
is expressed with integer powers so the finite comparison test is exact. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset

def root (x : ℝ) : ℝ := x ^ ((17 : ℝ)⁻¹)

theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg hx _

theorem root_pow {x : ℝ} (hx : 0 ≤ x) : (root x)^17 = x := by
  simpa only [root, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (by decide : 17 ≠ 0)

@[simp] theorem root_zero : root 0 = 0 := Real.zero_rpow (by norm_num)

variable {ι : Type*}

/-- Subadditivity at order 1/17, including zero cells. -/
theorem root_sum_le {A : Finset ι} {P : ι → ℝ} (hP : ∀ i ∈ A, 0 ≤ P i) :
    root (∑ i ∈ A, P i) ≤ ∑ i ∈ A, root (P i) := by
  let y := ∑ i ∈ A, root (P i)
  have hy : 0 ≤ y := sum_nonneg fun i hi => root_nonneg (hP i hi)
  by_contra! h
  have hpow := pow_lt_pow_left₀ (show y < _ from h) hy (by decide : 17 ≠ 0)
  rw [root_pow (sum_nonneg hP)] at hpow
  apply hpow.not_ge
  calc
    _ ≤ ∑ i ∈ A, root (P i) * y^16 := by
      refine sum_le_sum fun i hi => ?_
      have hu : root (P i) ≤ y :=
        single_le_sum (f := fun j => root (P j)) (fun j hj => root_nonneg (hP j hj)) hi
      have hb := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (root_nonneg (hP i hi)) hu 16) (root_nonneg (hP i hi))
      rw [← pow_succ', root_pow (hP i hi)] at hb
      exact hb
    _ = _ := by rw [← sum_mul]; change y * y^16 = y^17; ring

theorem pow_sum_le {A : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ A, 0 ≤ f i) :
    (∑ i ∈ A, f i)^17 ≤ (A.card : ℝ)^16 * ∑ i ∈ A, f i^17 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A
    (show (1 : ℝ) ≤ (↑(17 : ℕ) : ℝ) by norm_num) hf
  rw [show (↑(17 : ℕ) : ℝ) - 1 = ↑(16 : ℕ) by norm_num] at h
  simpa only [Real.rpow_natCast] using h

theorem root_moment {A : Finset ι} {P : ι → ℝ} (hP : ∀ i ∈ A, 0 ≤ P i) :
    (∑ i ∈ A, root (P i))^17 ≤ (A.card : ℝ)^16 * ∑ i ∈ A, P i := by
  have he : ∑ i ∈ A, root (P i)^17 = ∑ i ∈ A, P i :=
    sum_congr rfl fun i hi => root_pow (hP i hi)
  exact (pow_sum_le (A := A) (f := fun i => root (P i))
    (fun i hi => root_nonneg (hP i hi))).trans_eq (congrArg ((A.card : ℝ)^16 * ·) he)

end WeightedSpectrum.Affine
