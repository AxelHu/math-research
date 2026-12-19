import LinearRate.Quadrature

/-! Effective rank D_* and the rational comparisons used at small ranks. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross Finset

def effective (d : ℕ) : ℝ := ∑ m ∈ range d, weight m

theorem effective_formula (d : ℕ) :
    effective d = (d:ℝ) - ∑ m ∈ range d, 1 / (2*(m:ℝ)+1)^2 := by
  unfold effective weight
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem effective_step (d : ℕ) : effective (d+1) = effective d + weight d :=
  sum_range_succ weight d

theorem effective_ratio {d k : ℕ} (h : k ≤ d) {c : ℝ} (hc : 0 ≤ c)
    (h0 : (k:ℝ) ≤ c * effective k) (h1 : 1 ≤ c * weight k) :
    (d:ℝ) ≤ c * effective d := by
  induction d, h using Nat.le_induction with
  | base => exact h0
  | succ d hd ih =>
    rw [Nat.cast_add, Nat.cast_one, effective_step, mul_add]
    exact add_le_add ih (h1.trans (mul_le_mul_of_nonneg_left (weight_mono hd) hc))

theorem effective_two : effective 2 = 8/9 := by
  norm_num [effective, sum_range_succ, weight]

theorem effective_ge_two {d : ℕ} (h : 2 ≤ d) : (d:ℝ) ≤ 9/4 * effective d :=
  effective_ratio h (by norm_num) (by norm_num [effective_two]) (by norm_num [weight])

theorem effective_ge_three {d : ℕ} (h : 3 ≤ d) : (d:ℝ) ≤ 5/3 * effective d :=
  effective_ratio h (by norm_num) (by norm_num [effective, sum_range_succ, weight])
    (by norm_num [weight])

theorem effective_ge_four {d : ℕ} (h : 4 ≤ d) : (d:ℝ) ≤ 10/7 * effective d :=
  effective_ratio h (by norm_num) (by norm_num [effective, sum_range_succ, weight])
    (by norm_num [weight])

theorem effective_ge_five {d : ℕ} (h : 5 ≤ d) : (d:ℝ) ≤ 4/3 * effective d :=
  effective_ratio h (by norm_num) (by norm_num [effective, sum_range_succ, weight])
    (by norm_num [weight])

theorem effective_pos {d : ℕ} (h : 2 ≤ d) : 0 < effective d := by
  have hh : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast h
  linarith only [effective_ge_two h, hh]

variable {X : Type*} [Lattice X] [OrderTop X] (D : Dimension X)

theorem sum_weight : (∑ i ∈ indices D, weight (D.dim ⊤ - i)) = effective (D.dim ⊤) := by
  have he : (∑ i ∈ indices D, weight i) = effective (D.dim ⊤) := by
    apply sum_subset
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    intro i hi ho
    rw [mem_range] at hi
    rw [indices, mem_Ico] at ho
    rw [show i = 0 by omega, weight_zero]
  rw [← he]
  refine sum_bij (fun i _ => D.dim ⊤ - i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [indices, mem_Ico] at hi ⊢
    omega
  · intro i hi j hj hij
    change D.dim ⊤ - i = D.dim ⊤ - j at hij
    simp only [indices, mem_Ico] at hi hj
    omega
  intro j hj
  refine ⟨D.dim ⊤ - j, ?_, ?_⟩
  · simp only [indices, mem_Ico] at hj ⊢
    omega
  change D.dim ⊤ - (D.dim ⊤ - j) = j
  simp only [indices, mem_Ico] at hj
  omega

end LinearRate
