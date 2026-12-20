import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The exponential quotient controlling the profile curvature. -/

noncomputable section
namespace FiniteHeightDeficit
open Real

variable {q x : ℝ}

def gate (x : ℝ) := exp x - 1
def reciprocal (x : ℝ) := (gate x)⁻¹
def difference (q x : ℝ) := reciprocal x - q * reciprocal (q*x)

theorem gate_pos (hx : 0 < x) : 0 < gate x := sub_pos.mpr (one_lt_exp_iff.mpr hx)
theorem gate_neg (hx : x < 0) : gate x < 0 := sub_neg.mpr (exp_lt_one_iff.mpr hx)

theorem gate_ne (hx : x ≠ 0) : gate x ≠ 0 := by
  rcases hx.lt_or_gt with h|h
  · exact (gate_neg h).ne
  · exact (gate_pos h).ne'

theorem reciprocal_neg (hx : x ≠ 0) : reciprocal (-x) = -1 - reciprocal x := by
  have h : exp x - 1 ≠ 0 := gate_ne hx
  have hp := exp_pos x
  rw [reciprocal,reciprocal,gate,gate,exp_neg]
  have he : (exp x)⁻¹ - 1 = -(exp x-1)/exp x := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem difference_pos (hq : 1 < q) (hx : x ≠ 0) : 0 < difference q x := by
  have hq0 := zero_lt_one.trans hq
  have hu := gate_ne hx
  have hv := gate_ne (mul_ne_zero hq0.ne' hx)
  have hh := one_add_mul_self_lt_rpow_one_add
    (show -1 ≤ gate x by unfold gate; linarith [exp_pos x]) hu hq
  have he : gate (q*x) > q * gate x := by
    rw [show 1+gate x = exp x by unfold gate; ring,← exp_mul,mul_comm x q] at hh
    exact lt_sub_iff_add_lt.mpr ((add_comm _ _).trans_lt hh)
  have hp : 0 < gate x * gate (q*x) := by
    rcases hx.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg (gate_neg h) (gate_neg (mul_neg_of_pos_of_neg hq0 h))
    · exact mul_pos (gate_pos h) (gate_pos (mul_pos hq0 h))
  rw [difference,reciprocal,reciprocal]
  convert div_pos (sub_pos.mpr he) hp using 1
  field_simp

theorem difference_range (hq : 1 < q) (hx : 0 < x) :
    0 < difference q x ∧ difference q x < q - 1 := by
  refine ⟨difference_pos hq hx.ne',?_⟩
  have h := difference_pos hq (neg_ne_zero.mpr hx.ne')
  rw [difference,mul_neg,reciprocal_neg hx.ne',
      reciprocal_neg (mul_pos (zero_lt_one.trans hq) hx).ne'] at h
  unfold difference
  linarith

theorem reciprocal_deriv (hx : 0 < x) :
    HasDerivAt reciprocal (-(reciprocal x + reciprocal x ^ 2)) x := by
  have h := (gate_pos hx).ne'
  have hg : HasDerivAt gate (exp x) x := (hasDerivAt_exp x).sub_const 1
  convert hg.inv h using 1
  rw [reciprocal,show exp x = gate x + 1 by rw [gate]; ring]
  field_simp

theorem log_gate_deriv (hx : 0 < x) :
    HasDerivAt (fun z => log (gate z)) (1 + reciprocal x) x := by
  have h := (gate_pos hx).ne'
  have hg : HasDerivAt gate (exp x) x := (hasDerivAt_exp x).sub_const 1
  convert hg.log h using 1
  rw [reciprocal,show exp x = gate x + 1 by rw [gate]; ring]
  field_simp

end FiniteHeightDeficit
