import PNWave

/-! # Moving the grid by a bounded carry -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- If a real tail is reduced modulo one, a nonnegative carry shifts
the entire grid. Only the boundary terms matter. -/
theorem shifted_grid (F : ℕ → ℂ) (M k : ℕ) (h : ∀ j, ‖F j‖ ≤ 1) :
    ‖(∑ j ∈ range M, F (j+k)) - ∑ j ∈ range M, F j‖ ≤ 2*k := by
  have shift :
      (∑ j ∈ range M, F (j+k)) - ∑ j ∈ range M, F j =
      (∑ j ∈ range k, F (M+j)) - ∑ j ∈ range k, F j := by
    have eq := (sum_range_add F k M).symm.trans
      ((congrArg (fun n => ∑ j ∈ range n, F j) (add_comm k M)).trans
      (sum_range_add F M k))
    simp_rw [add_comm k _] at eq
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using eq)
  have aux (m : ℕ) :
      ‖∑ i ∈ range k, F (m+i)‖ ≤ (k:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_card_nsmul (range k) (fun i => ‖F (m+i)‖) (1:ℝ)
      (fun _ _ => h _)
  rw [shift,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (aux M) (by simpa using aux 0))

end Normality
