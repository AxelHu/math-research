import PNTrace

/-! # No accumulation of errors along a long chain -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

theorem join_estimate (x : ℕ → ℂ) (v : ℂ) (m n : ℕ) :
    ‖err x v 0 (m+n)‖ ≤ ‖err x v 0 m‖ + ‖err x v m n‖ := by
  rw [err_join,zero_add]
  exact norm_add_le _ _

/-- When the next segment dominates the past, the error at its end
is bounded afresh, regardless of the number of links in the chain. -/
theorem reset (x : ℕ → ℂ) (v : ℂ) {m n R : ℕ} {e : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (past : 2*(m:ℝ) ≤ e*(m+n:ℝ)) (word : 2*(R:ℝ) ≤ e*m)
    (h : ‖err x v m n‖ ≤ n*e + 2*R) :
    ‖err x v 0 (m+n)‖ ≤ 2*e*(m+n:ℝ) := by
  refine (join_estimate x v m n).trans ?_
  linarith [err_trivial x v 0 m hx hv]

theorem path_bound (x : ℕ → ℂ) (u v : ℂ) {m n R : ℕ} {e : ℝ}
    (he : 0 ≤ e) (h : ‖err x u 0 m‖ ≤ 2*e*m) (gap : ‖u-v‖ ≤ e)
    (word : 2*(R:ℝ) ≤ e*m) (now : ‖err x v m n‖ ≤ n*e + 2*R) :
    ‖err x v 0 (m+n)‖ ≤ 4*e*(m+n:ℝ) := by
  have eq : err x v 0 m = err x u 0 m + (m:ℂ)*(u-v) := by
    unfold err
    ring
  have old : ‖err x v 0 m‖ ≤ 3*e*m := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) m)]
  refine (join_estimate x v m n).trans ?_
  linarith [mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]

end Normality
