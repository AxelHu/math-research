import EntropySecondOrder.Occupation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The scalar tent and its integration weight

Use globally continuous formulas for the weight, including at 0 and 1.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

def tent (x : ℝ) := min x (2 * (1-x) / 3)

def weight (x : ℝ) := (max (1-x) (3*x/2))⁻¹

def G (x : ℝ) := ∫ z in 0..x, weight z

def fixedCost := log (5/3) + (2/3) * log (5/2)

theorem weight_low (x : ℝ) : 3/5 ≤ max (1-x) (3*x/2) := by
  rcases le_total x (2/5) with h|h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem weight_bounds (x : ℝ) : 0 ≤ weight x ∧ weight x ≤ 5/3 := by
  have h := weight_low x
  have hp : 0 < max (1-x) (3*x/2) := by linarith
  unfold weight
  exact ⟨inv_nonneg.mpr hp.le,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith)⟩

theorem weight_cont : Continuous weight :=
  ((continuous_const.sub continuous_id').max
    ((continuous_const.mul continuous_id').div_const _)).inv₀
    (fun x => (show 0 < max (1-x) (3*x/2) by linarith only [weight_low x]).ne')

theorem G_deriv (x : ℝ) : HasDerivAt G (weight x) x :=
  EntropyIncrements.area_deriv ⟨_,weight_cont⟩ 0 x

theorem tent_eq (x : ℝ) : tent x = weight x * (x * (1-x)) := by
  unfold tent weight
  rcases le_total x (2/5) with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith),
        ← mul_assoc, mul_comm _ x, mul_assoc, inv_mul_cancel₀ (by linarith),mul_one]
  · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    apply mul_left_cancel₀ (show 3*x/2 ≠ 0 by linarith)
    rw [← mul_assoc (3*x/2) (3*x/2)⁻¹, mul_inv_cancel₀ (by linarith)]
    ring

theorem tent_cont : Continuous tent :=
  continuous_id'.min ((continuous_const.mul (continuous_const.sub continuous_id')).div_const _)

theorem tent_upper (x : ℝ) : tent x ≤ 2 * (1-x) / 3 := min_le_right _ _

theorem tent_nonneg {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : 0 ≤ tent x :=
  le_min h.1 (by linarith only [h.2])

theorem tent_lip (x y : ℝ) :
    tent x - tent y ≤ (x-y)/6 + 5/6*|x-y| := by
  unfold tent
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  rcases le_total y (2*(1-y)/3) with h|h
  · rw [min_eq_left h]
    linarith only [h₁, min_le_left x (2*(1-x)/3)]
  · rw [min_eq_right h]
    linarith only [h₂, min_le_right x (2*(1-x)/3)]

theorem G_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/3) : x ≤ G x := by
  have h : ∫ _t in (0:ℝ)..x, (1:ℝ) ≤ G x := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (weight_cont.intervalIntegrable _ _)
    intro t ht
    have hu' : max (1-t) (3*t/2) ≤ 1 :=
      max_le (by linarith only [ht.1]) (by linarith only [ht.2,hu])
    exact (one_le_inv₀ (show 0 < max (1-t) (3*t/2) by
      linarith only [weight_low t])).mpr hu'
  simpa using h

theorem G_one : G 1 = fixedCost := by
  have lo : ∫ t in (0:ℝ)..2/5, weight t = -log (1-2/5) - -log (1-0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -log (1-t))
      _ (weight_cont.intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2/5)] at hx
    have h := ((((hasDerivAt_id' x).const_sub 1).log
      (by dsimp; linarith only [hx.2])).neg)
    unfold weight
    rw [max_eq_left (by linarith only [hx.2])]
    convert h using 1
    simp [div_eq_mul_inv]
  have hi : ∫ t in (2:ℝ)/5..1, weight t = 2/3 * log 1 - 2/3 * log (2/5) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2/3 * log t)
      _ (weight_cont.intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le (by norm_num : (2:ℝ)/5 ≤ 1)] at hx
    have h := (((hasDerivAt_id' x).log (by dsimp; linarith only [hx.1])).const_mul (2/3))
    unfold weight
    rw [max_eq_right (by linarith only [hx.1])]
    convert h using 1
    ring
  unfold G fixedCost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weight_cont.intervalIntegrable 0 (2/5)) (weight_cont.intervalIntegrable (2/5) 1),
    lo,hi,sub_zero,log_one,show 1-(2:ℝ)/5=(5/3:ℝ)⁻¹ by norm_num,
    show (2:ℝ)/5=(5/2:ℝ)⁻¹ by norm_num,log_inv, log_inv]
  ring

end EntropySecondOrder
