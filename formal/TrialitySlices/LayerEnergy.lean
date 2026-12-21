import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Passing from two spherical layers to a squared integral

The vectors can be the individual layers in real L². The pair bound
needs only an upper bound on their inner product. The counting input
is used at and above the inverse frequency, including all diagonal pairs.
-/

namespace TrialitySlices

open Finset
open scoped RealInnerProductSpace

variable {ι : Type*}

/-- A bound independent of the number of scales. -/
theorem geometric_cost {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have he : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_sub (r ^ n) 1, ← neg_sub r 1, neg_div_neg_eq]
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hr1.le)

noncomputable def shellFactor (b : ℝ) : ℝ :=
  2 ^ b * (1 / (1 - 2 ^ (b - 2)))

theorem shellFactor_pos {b : ℝ} (hb : b < 2) : 0 < shellFactor b := by
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (sub_neg.mpr hb)
  exact mul_pos (by positivity) (one_div_pos.mpr (sub_pos.mpr hr))

private theorem shell_cost {S : ℝ} (hS : 0 < S) (C K b : ℝ) (n : ℕ) :
    C * S / ((2 : ℝ) ^ n) ^ 2 * (K * ((2 : ℝ) ^ (n + 1) / S) ^ b) =
    C * K * S ^ (1 - b) * 2 ^ b * (2 ^ (b - 2)) ^ n := by
  rw [Real.div_rpow (by positivity) hS.le, pow_succ (2 : ℝ) n, Real.mul_rpow (by positivity)
    (by norm_num), ← Real.rpow_natCast_mul (by norm_num), mul_comm (↑n : ℝ) b,
    Real.rpow_mul_natCast (by norm_num), Real.rpow_sub hS, Real.rpow_one,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two, div_pow, pow_right_comm]
  field_simp

/-- The estimate for one row, allowing negative scalar products. -/
theorem shell_row {s : Finset ι} {a δ u : ι → ℝ} {S b C K : ℝ}
    (hS : 0 < S) (hb : b < 2) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ δ i)
    (pair : ∀ i ∈ s, u i ≤ C * S / (1 + S * δ i) ^ 2)
    (count : ∀ r : ℝ, S⁻¹ ≤ r → (∑ i ∈ s with δ i ≤ r, a i) ≤ K * r ^ b) :
    ∑ i ∈ s, a i * u i ≤ C * K * S ^ (1 - b) * shellFactor b := by
  have hnear : ∀ i, ∃ n : ℕ, (2 : ℝ) ^ n ≤ 1 + S * δ i ∧
      1 + S * δ i < (2 : ℝ) ^ (n + 1) := fun i ↦
    exists_nat_pow_near (le_add_of_nonneg_right (mul_nonneg hS.le (hd i))) (by norm_num)
  choose m hm using hnear
  obtain ⟨N, hN⟩ := exists_nat_subset_range (s.image m)
  have hmN : ∀ i ∈ s, m i ∈ range N := fun i hi ↦ hN (mem_image_of_mem _ hi)
  rw [← sum_fiberwise_of_maps_to hmN]
  calc
    _ ≤ ∑ n ∈ range N, C * K * S ^ (1 - b) * 2 ^ b * (2 ^ (b - 2)) ^ n := by
      refine sum_le_sum fun n _ ↦ ?_
      rw [← shell_cost hS]
      have hcn : 0 ≤ C * S / ((2 : ℝ) ^ n) ^ 2 := by positivity
      let r : ℝ := 2 ^ (n + 1) / S
      have hr : S⁻¹ ≤ r := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hS.le
      have hsub : s.filter (fun i ↦ m i = n) ⊆ s.filter (fun i ↦ δ i ≤ r) := by
        intro i hi
        obtain ⟨hi', hn⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨hi', (le_div_iff₀ hS).mpr ?_⟩
        rw [mul_comm, ← hn]
        exact (le_add_of_nonneg_left zero_le_one).trans (hm i).2.le
      have hsum := sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun i _ _ ↦ ha i)
      apply le_trans _ (mul_le_mul_of_nonneg_left (hsum.trans (count r hr)) hcn)
      rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi', hn⟩ := mem_filter.mp hi
      rw [mul_comm (a i), ← hn]
      apply mul_le_mul_of_nonneg_right _ (ha i)
      exact (pair i hi').trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (hm i).1 2))
    _ ≤ _ := by
      rw [← mul_sum, shellFactor, ← mul_assoc]
      have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (sub_neg.mpr hb)
      exact mul_le_mul_of_nonneg_left (geometric_cost (by positivity) hr N) (by positivity)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared norm of the weighted sum, from the mass and pair bounds. -/
theorem layer_energy {s : Finset ι} {a : ι → ℝ} {δ : ι → ι → ℝ}
    {u : ι → F} {S b C K A : ℝ}
    (hS : 0 < S) (hb : b < 2) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i j, 0 ≤ δ i j)
    (mass : ∑ i ∈ s, a i ≤ A)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫ ≤ C * S / (1 + S * δ i j) ^ 2)
    (count : ∀ i ∈ s, ∀ r : ℝ, S⁻¹ ≤ r →
      (∑ j ∈ s with δ i j ≤ r, a j) ≤ K * r ^ b) :
    ‖∑ i ∈ s, a i • u i‖ ^ 2 ≤ A * (C * K * S ^ (1 - b) * shellFactor b) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hfac := shellFactor_pos hb
  apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  simp_rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (shell_row hS hb hC hK ha (hd i) (pair i hi)
    (count i hi)) (ha i)

end TrialitySlices
