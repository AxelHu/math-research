import CutOverlaps.HistoryPlaneSignal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A bounded imaginary part gives a bounded number of turns, even
when the two approximating logarithms straddle the branch cut. -/

namespace CutOverlaps.PlaneGain

theorem turns {X Y : ℂ} {C : ℝ} (close : dist X Y ≤ 1) (bound : |Y.im| ≤ C) :
    ∃ k : ℤ, |k| ≤ (⌈C + 5⌉₊ : ℤ) ∧
      dist (Complex.log (Complex.exp X)) (Y + (k:ℂ)*(2*Real.pi*Complex.I)) ≤ dist X Y := by
  obtain ⟨k,eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero X))
  refine ⟨k,?_,by rw [eq,dist_add_right]⟩
  have size : |X.im - Y.im| ≤ 1 := by
    rw [dist_eq_norm] at close
    exact (Complex.abs_im_le_norm (X-Y)).trans close
  have angle : |(Complex.log (Complex.exp X)).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi _
  have arise : (Complex.log (Complex.exp X)).im = X.im + (k:ℝ) * (2*Real.pi) := by
    rw [eq]
    simp
  have small : |(k:ℝ) * (2*Real.pi)| ≤ C + 5 := by
    rw [arise,abs_le] at angle
    rw [abs_le] at bound size ⊢
    constructor <;> linarith only [angle,size,bound,Real.pi_lt_four]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)] at small
  have cheap := le_mul_of_one_le_right (abs_nonneg (k:ℝ))
    (show (1:ℝ) ≤ 2*Real.pi by linarith only [Real.pi_gt_three])
  have le := (cheap.trans small).trans (Nat.le_ceil (C + 5))
  exact_mod_cast le

end CutOverlaps.PlaneGain
