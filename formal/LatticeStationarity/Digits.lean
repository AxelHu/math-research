import Mathlib.NumberTheory.NumberField.ProductFormula

/-! After division by the last power in the first occupied interval,
a possible cancellation has two descriptions. One involves negative
powers on a bounded interval. The other starts after a gap, with
no bound on the number of later digits. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] {β : K} {n : ℕ} {a : ℕ → K}

def expansion (β : K) (a : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range n, a i * β ^ i

def Uses (S : Finset K) (a : ℕ → K) (n : ℕ) : Prop :=
  ∀ i < n, a i ∈ S

structure Cancellation (S : Finset K) (β : K) (n g : ℕ) (z : K) : Prop where
  left : ∃ a : ℕ → K, Uses S a n ∧ z = expansion β⁻¹ a n
  right : ∃ (m : ℕ) (a : ℕ → K), Uses S a m ∧ -z = β ^ g * expansion β a m

theorem expansion_mul (d : K) :
    d * expansion β a n = expansion β (fun i => d * a i) n := by
  simp [expansion, mul_sum, mul_assoc]

theorem Cancellation.scale {S : Finset K} {g : ℕ} {z : K}
    (h : Cancellation S β n g z) (d : K) [DecidableEq K] :
    Cancellation (S.image (fun s => d*s)) β n g (d*z) := by
  obtain ⟨⟨a,ha,he⟩,m,b,hb,hf⟩ := h
  constructor
  · refine ⟨fun i => d*a i, fun i hi => mem_image_of_mem _ (ha i hi), ?_⟩
    rw [he, expansion_mul]
  · refine ⟨m, fun i => d*b i, fun i hi => mem_image_of_mem _ (hb i hi), ?_⟩
    rw [← mul_neg, hf, mul_left_comm, expansion_mul]

theorem interval_bound (v : AbsoluteValue K ℝ) (hv : v β ≤ 1) {A : ℝ}
    (ha : ∀ i < n, v (a i) ≤ A) : v (expansion β a n) ≤ n * A := by
  apply (v.sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, A := by
      refine sum_le_sum ?_
      intro i hi
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (v.nonneg _)
        (pow_le_one₀ (v.nonneg _) hv)).trans (ha i (mem_range.mp hi))
    _ = _ := by simp

theorem geometric_bound (v : AbsoluteValue K ℝ) (hv : v β < 1) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i < n, v (a i) ≤ A) : v (expansion β a n) ≤ A / (1 - v β) := by
  apply (v.sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range n, A * (v β) ^ i := by
      refine sum_le_sum ?_
      intro i hi
      rw [map_mul, map_pow]
      exact mul_le_mul_of_nonneg_right (ha i (mem_range.mp hi)) (pow_nonneg (v.nonneg _) _)
    _ ≤ _ := by
      rw [← mul_sum, geom_sum_eq hv.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hA (sub_le_self _ (pow_nonneg (v.nonneg _) _)))
        (sub_nonneg.mpr hv.le)

end LatticeStationarity
