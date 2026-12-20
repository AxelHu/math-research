import DeathKernels.Commutant

/-! Coherence of adjacent Newton rows, finite positivity and total
variation contraction. All comparisons apply also to signed data. -/

noncomputable section
namespace DeathKernels.Rates

open Finset

variable (R : Rates)

theorem link (a : ℕ → ℝ) (n i : ℕ) :
    R.x (n+1) * R.newton a n i =
      (R.x (n+1) - R.x i) * R.newton a (n+1) i +
        R.x (i+1) * R.newton a (n+1) (i+1) := by
  have h := (R.commutes_iff (R.newton_lower a)).mp (R.commutes_newton a) (n+1) i
  rw [Nat.add_sub_cancel] at h
  linarith only [h]

theorem prev_nonneg (a : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, 0 ≤ R.newton a (n+1) i) (i : ℕ) :
    0 ≤ R.newton a n i := by
  by_cases hi : i ≤ n
  · apply nonneg_of_mul_nonneg_right _ (R.pos (Nat.succ_pos n))
    rw [link]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr (R.strict.monotone (by omega))) (h _))
      (mul_nonneg (R.pos (Nat.succ_pos _)).le (h _))
  · rw [R.newton_lower a (not_le.mp hi)]

theorem prev_nonneg_all (a : ℕ → ℝ) {n m : ℕ} (hm : m ≤ n)
    (h : ∀ i, 0 ≤ R.newton a n i) (i : ℕ) : 0 ≤ R.newton a m i := by
  induction n, hm using Nat.le_induction with
  | base => exact h i
  | succ n _ ih => exact ih (R.prev_nonneg a n h)

theorem terminal_iff (a : ℕ → ℝ) (n : ℕ) :
    (∀ i, 0 ≤ R.newton a n i) ↔
      ∀ i d, i+d ≤ n → 0 ≤ R.coeff a i d := by
  constructor
  · intro h i d hd
    have hh := R.prev_nonneg_all a hd h i
    rw [entry] at hh
    exact nonneg_of_mul_nonneg_right hh (R.factor_pos i d)
  · intro h i
    unfold newton
    split
    · exact mul_nonneg (R.factor_pos _ _).le (h _ _ (by omega))
    · exact le_rfl

def discrepancy (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), |R.newton a n i - R.newton b n i|

theorem discrepancy_step (a b : ℕ → ℝ) (n : ℕ) :
    R.discrepancy a b n ≤ R.discrepancy a b (n+1) := by
  let v (i : ℕ) := R.newton a (n+1) i - R.newton b (n+1) i
  let u (i : ℕ) := R.x i * |v i|
  have hn := R.pos (Nat.succ_pos n)
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      R.x (n+1) * |R.newton a n i - R.newton b n i| ≤
        R.x (n+1) * |v i| + (u (i+1) - u i) := by
    have hx : 0 ≤ R.x (n+1) - R.x i := sub_nonneg.mpr (R.strict (mem_range.mp hi)).le
    have e : R.x (n+1) * (R.newton a n i - R.newton b n i) =
        (R.x (n+1) - R.x i) * v i + R.x (i+1) * v (i+1) := by
      unfold v
      rw [mul_sub, link, link]
      ring
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (R.pos (Nat.succ_pos i))]
    unfold u
    exact le_of_eq (by ring)
  apply (mul_le_mul_iff_right₀ hn).mp
  unfold discrepancy
  rw [mul_sum]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib, sum_range_sub, ← mul_sum, sum_range_succ _ (n+1)]
  unfold u v
  rw [R.zero]
  ring

theorem discrepancy_mono (a b : ℕ → ℝ) : Monotone (R.discrepancy a b) :=
  monotone_nat_of_le_succ (R.discrepancy_step a b)

end DeathKernels.Rates
