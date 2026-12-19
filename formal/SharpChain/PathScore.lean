import SharpChain.PathGain
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

namespace SharpChain

namespace Path

variable (p : ℝ) {h x : ℕ → ℝ}

/-- A four-point move splits off one of four possible prefixes. Strong
induction on length therefore suffices, with no simplex minimization. -/
theorem gain_bound (hh : ∀ i, h i ^ 2 ≤ 7/50) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) : Bounded p h x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · intro i u v w hu hv hw
      simp only [gain]
      have hc : 0 ≤ capacity 0 := by norm_num [capacity]
      exact mul_nonneg hc (sq_nonneg p)
    · intro i u v w hu hv hw
      have hc : capacity 1 = 1 := by norm_num [capacity]
      simp only [gain, hc, add_zero, one_mul]
      exact le_trans (sub_le_self _ (link_pos (hh i) (hh (i+1)) hu hv))
        (single_bound _ _ _)
    · intro i u v w hu hv hw
      have hc : capacity 2 = 200/189 := by norm_num [capacity]
      simp only [gain, hc, add_zero]
      have he := pair_bound p (h i) (h (i+1)) u v
      unfold two at he
      linarith only [he, link_pos (hh (i+1)) (hh (i+2)) hv hw]
    · intro i u v w hu hv hw
      have hc : capacity 3 = 2 := by norm_num [capacity]
      simp only [gain, hc, add_zero]
      have he := triple_bound p (hh i) (hh (i+1)) (hh (i+2)) hu hv hw
      unfold three two at he
      linarith only [he, link_pos (hh (i+2)) (hh (i+3)) hw (hx (i+3))]
    · exact gain_step hh hx ih

theorem gain_sum (h x : ℕ → ℝ) (n i : ℕ) :
    gain p h x n i (x i) (x (i+1)) (x (i+2)) =
      ∑ j ∈ Finset.range n,
        (reward p (h (i+j)) (x (i+j)) -
          link (h (i+j)) (h (i+j+1)) (x (i+j)) (x (i+j+1))) := by
  induction n generalizing i with
  | zero => simp [gain]
  | succ n ih =>
    rw [gain, ih (i+1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro j _
    rw [show i+1+j = i+(j+1) from by omega]

theorem gain_range (hh : ∀ i, h i ^ 2 ≤ 7/50) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) :
    ∑ i ∈ Finset.range n,
         (reward p (h i) (x i) - link (h i) (h (i+1)) (x i) (x (i+1)))
      ≤ capacity n * p^2 := by
  have he := gain_bound p hh hx n 0 (x 0) (x 1) (x 2) (hx _) (hx _) (hx _)
  rw [gain_sum p h x n 0] at he
  simpa only [Nat.zero_add] using he

end Path

end SharpChain
