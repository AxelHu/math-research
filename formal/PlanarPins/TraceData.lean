import PlanarPins.Widths

/-! An operator-norm interface for the trace recursion. The trace bounds are proved from singular values. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

/-- One mild power absorbs all logarithmic spectral factors. -/
theorem log_budget {R t : ℝ} (hr : 1 ≤ R) (l : Line t) :
    1+log R ≤ (1+1/growth t)*R^(growth t) := by
  have hg : 0 < growth t := div_pos l.m (by norm_num)
  have hp := zero_lt_one.trans_le hr
  have hh := log_le_sub_one_of_pos (rpow_pos_of_pos hp (growth t))
  rw [log_rpow hp] at hh
  have hw : log R ≤ 1/growth t * R^(growth t) := by
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ hg]
    linarith only [hh]
  linarith only [hw,one_le_rpow hr hg.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- op gives the norm before taking its trace power. The data describe
the global and short-annulus operator estimates, the spectral expansion,
and the real cycle phase. No integrated bound or list is assumed. -/
structure Data (P : Packet μ) (t R C : ℝ) where
  line : Line t
  base : 1 ≤ R
  pos : 0 ≤ C
  op : ℕ → ℝ → ℝ
  spectrum : ∀ j ≤ rank t, ∀ r : ℝ,
    Spectrum (momentOrder t) (P.signal j r) (op j r) (C*R^(growth t))
  global : ∀ j ≤ rank t, ∀ r, op j r ≤ C
  localNorm : ∀ j < rank t, ∀ r, R^(level t j-margin t/200) ≤ |r| →
    |r| ≤ R^(level t j) → op j r ≤ C*R^(-margin t/600)

namespace Data

variable {P : Packet μ} {t R C : ℝ} (D : Data P t R C)

include D

theorem positive {j : ℕ} (hj : j ≤ rank t) (r : ℝ) : 0 ≤ P.signal j r :=
  (D.spectrum j hj r).positive

theorem budget : 0 ≤ momentBudget t C :=
  mul_nonneg (pow_nonneg D.pos _) D.pos

theorem all {j : ℕ} (hj : j ≤ rank t) (r : ℝ) :
    P.signal j r ≤ momentBudget t C*R^(growth t) := by
  simpa only [mul_zero,zero_add] using moment_power D.base D.pos (D.spectrum j hj r) 0
    (by rw [rpow_zero,mul_one];exact D.global j hj r)

theorem middle {j : ℕ} (hj : j < rank t) (r : ℝ)
    (hv : R^(width t (j+1)) ≤ |r|) (hs : |r| ≤ R^(width t j)*R^(gap t)) :
    P.signal j r ≤ momentBudget t C * R^(-7*rho t/3+growth t) := by
  have hp := zero_lt_one.trans_le D.base
  rw [←rpow_add hp,width,sub_add_cancel] at hs
  have h := D.localNorm j hj r
    ((rpow_le_rpow_of_exponent_le D.base (contained D.line j)).trans hv) hs
  exact (moment_power D.base D.pos (D.spectrum j hj.le r) _ h).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
      (add_le_add D.line.trace_gain le_rfl)) D.budget)

end Data
end Trace

end PlanarPins
