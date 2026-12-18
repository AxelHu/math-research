import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Choose the fixed block-smoothing cutoff and then enough copies.
The number depends on the fixed block-relative scale and the common
increment bound, not on the number of levels or final cell. -/
noncomputable section
namespace ConditionalPowers.CopyCutoffChoice
open Real

theorem copy_cutoff_choice {s D : ℝ} (hs : 0<s) (d : ℕ) :
    ∃ R : ℝ, 0≤R ∧ exp (-(s^2/2)*R^2)≤s^d ∧
      ∃ N : ℕ, 1≤N ∧ ∀ p : ℕ, N≤p → 4*R*D≤sqrt (p:ℝ) := by
  let B := max 0 (-(log (s^d)))
  have hB : 0≤B := le_max_left _ _
  let R := sqrt (2*B)/s
  have hR : 0≤R := by dsimp only [R]; positivity
  refine ⟨R,hR,?_,?_⟩
  · have hh : -(s^2/2)*R^2= -B := by
      dsimp only [R]
      rw [div_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hB)]
      field_simp
    rw [hh,← exp_log (pow_pos hs d),exp_le_exp]
    exact neg_le.mp (le_max_right 0 (-(log (s^d))))
  · obtain ⟨N,hN⟩ := exists_nat_ge ((4*R*D)^2)
    refine ⟨N+1,by omega,?_⟩
    intro p hp
    have hp' : (N:ℝ)≤p := by exact_mod_cast (show N≤p by omega)
    exact Real.le_sqrt_of_sq_le (hN.trans hp')

end ConditionalPowers.CopyCutoffChoice
