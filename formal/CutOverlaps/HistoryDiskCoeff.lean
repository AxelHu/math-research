import CutOverlaps.HistoryDiskPoly

/-! Uniform control of the full coefficient norm and a sharper
estimate on the coordinates above the first truncation. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

variable {C δ H : ℝ} {d D : ℕ} {γ : ℂ} {u v : ℂ → ℂ} {I : Set ℂ}

def weight (D : ℕ) (r C : ℝ) := (max 1 (2/r))^D*C

theorem Bound.high (h : Bound f 0 r C) (pg : 0 < ‖γ‖) (unit : ‖γ‖ ≤ 1)
    {j : ℕ} (low : 1 < j) (high : j ≤ D) (hj : d < j) :
    ‖scaled f γ j‖ ≤ weight D r C * ‖γ‖^d := by
  have pr := h.positive
  have pc := h.nn
  have upper : ‖coeff 0 f j‖ ≤ weight D r C := by
    refine (h.coeff_le j).trans (mul_le_mul_of_nonneg_right ?_ pc)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) high)
  rw [scaled,if_neg low.ne',sub_zero,norm_div,norm_mul,norm_pow,div_le_iff₀ pg,
    mul_assoc,←pow_succ]
  exact mul_le_mul upper (pow_le_pow_of_le_one pg.le unit hj) (pow_nonneg pg.le _)
    ((norm_nonneg _).trans upper)

theorem Transition.small {T : ℂ → ℂ} (h : Transition T u v γ I r C δ ε)
    (pg : 0 < ‖γ‖) (unit : ‖γ‖ ≤ 1) (D : ℕ) :
    ‖correction D T γ‖ ≤ max δ (weight D r C * ‖γ‖) := by
  have pd := (norm_nonneg _).trans h.zero
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left pd)).mpr ?_
  intro j
  change ‖scaled T γ j.val‖ ≤ _
  by_cases j0 : j.val = 0
  · refine le_trans ?_ (le_max_left _ _)
    simpa [scaled,j0,coeff,drop] using h.zero
  by_cases j1 : j.val = 1
  · refine le_trans ?_ (le_max_left _ _)
    simpa [scaled,j1,coeff,drop,dslope_same,norm_pos_iff.mp pg] using h.first
  refine le_trans ?_ (le_max_right _ _)
  simpa only [pow_one] using h.reg.high pg unit (d := 1) (j := j.val) (by omega)
    (Nat.le_of_lt_succ j.isLt) (by omega)

end CutOverlaps.History.Disks
