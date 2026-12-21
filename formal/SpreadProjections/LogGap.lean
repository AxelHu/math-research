import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SpreadProjections.Entropy

/-! A scalar relative-entropy inequality sharp to second order at one. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

namespace Pinsker

def gap (x : ℝ) := x * log x - x + 1 - (3/2) * (x-1)^2 / (x+2)

def slope (x : ℝ) := log x - 3/2 + (27/2) / (x+2)^2

def curve (x : ℝ) := (x-1)^2 * (x+8) / (x * (x+2)^3)

theorem slope_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt slope (curve x) x := by
  have h : x + 2 ≠ 0 := by positivity
  have hd := ((Real.hasDerivAt_log hx.ne').sub_const (3/2)).add
    ((hasDerivAt_const x (27/2:ℝ)).div (((hasDerivAt_id' x).add_const 2).pow 2)
      (show (x+2)^2 ≠ 0 by positivity))
  convert hd using 1
  unfold curve
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem gap_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have h : x + 2 ≠ 0 := by positivity
  have hd := ((((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).sub
    (hasDerivAt_id' x)).add_const 1).sub
      (((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (3/2)).div
        ((hasDerivAt_id' x).add_const 2) h)
  convert hd using 1
  unfold slope
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem slope_mono : MonotoneOn slope (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ hx => (slope_deriv hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (slope_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(slope_deriv hp).deriv, curve]
    positivity

theorem gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have hs : slope 1 = 0 := by norm_num [slope]
  have hg : gap 1 = 0 := by norm_num [gap]
  rw [← hg]
  rcases le_total x 1 with h|h
  · have ha : AntitoneOn gap (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun _ hy => (gap_deriv (hx.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (gap_deriv (hx.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hp := hx.trans_le (interior_subset hy).1
        rw [(gap_deriv hp).deriv, ← hs]
        exact slope_mono hp (zero_lt_one : (0:ℝ) < 1) (interior_subset hy).2
    exact ha ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have ha : MonotoneOn gap (Set.Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun _ hy => (gap_deriv (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (gap_deriv (zero_lt_one.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hp := zero_lt_one.trans_le (interior_subset hy).1
        rw [(gap_deriv hp).deriv, ← hs]
        exact slope_mono (zero_lt_one : (0:ℝ) < 1) hp (interior_subset hy).1
    exact ha ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem tangent_square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hac : 0 < x → 0 < y)
    (r : ℝ) : (x - y) + 2*r*(x-y) - (2/3)*r^2*(x+2*y) ≤ x * log (x/y) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp only [zero_mul, zero_add, zero_sub]
    nlinarith [mul_nonneg (sq_nonneg (2*r+3/2)) hy]
  have hp := hac hx
  have hd : 0 < x + 2*y := by positivity
  have hg := mul_nonneg hp.le (gap_nonneg (div_pos hx hp))
  have hid : y * gap (x/y) = x * log (x/y) - x + y - 3/2 * (x-y)^2 / (x+2*y) := by
    rw [gap]
    have ht : x/y + 2 ≠ 0 := by positivity
    field_simp
  rw [hid] at hg
  have hk := (div_le_iff₀ hd).mp (sub_nonneg.mp hg)
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [hk, sq_nonneg (3*(x-y)-2*r*(x+2*y))]

end Pinsker

end SpreadProjections
