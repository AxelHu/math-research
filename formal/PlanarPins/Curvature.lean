import PlanarPins.Recursion

/-! A second-difference estimate from bounded cycle phases. No reproducing kernel is required. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

theorem cos_drop (a b : ℝ) :
    2*cos a - b^2 ≤ cos (a+b)+cos (a-b) := by
  rw [cos_add,cos_sub]
  have h : 1-b^2/2 ≤ cos b := one_sub_sq_div_two_le_cos
  linarith only [h,mul_nonneg (sub_nonneg.mpr (cos_le_one a)) (sub_nonneg.mpr (cos_le_one b))]

theorem wave_drop {H v : ℝ} (h : |2*π*v| ≤ H) (r x : ℝ) :
    2*wave v r-H^2*x^2 ≤ wave v (r+x)+wave v (r-x) := by
  unfold wave
  rw [mul_add,mul_sub]
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  exact le_trans (sub_le_sub_left (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg x)) _) (cos_drop _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem Packet.curvature (P : Packet μ) {H : ℝ} (h : ∀ z, |2*π*P.phase z| ≤ H)
    (j : ℕ) (r x : ℝ) :
    2*P.signal j r-H^2*x^2*P.signal j 0 ≤ P.signal j (r+x)+P.signal j (r-x) := by
  have hi := (P.wave_int j r).const_mul (2:ℝ)
  have hj := (P.coeff_int j).const_mul (H^2*x^2)
  have ha := P.wave_int j (r+x)
  have hb := P.wave_int j (r-x)
  rw [P.at_zero]
  unfold Packet.signal
  rw [←integral_const_mul,←integral_const_mul,←integral_sub hi hj,←integral_add ha hb]
  apply integral_mono (hi.sub hj) (ha.add hb)
  intro z
  simp only [Pi.add_apply,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left (wave_drop (h z) r x) (P.coeff_nn j z)]

def widthCost (t C H : ℝ) := 1+H^2*momentBudget t C
def radPower (t : ℝ) := -(momentOrder t:ℝ)*xi t-growth t
def threshold (t : ℝ) := -(2*(momentOrder t:ℝ))*xi t
def radius (t R C H : ℝ) := R^(radPower t)/widthCost t C H

namespace Data

variable {P : Packet μ} {t R C : ℝ} (D : Data P t R C)

include D

theorem denominator (H : ℝ) : 1 ≤ widthCost t C H :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) D.budget)

theorem radius_bounds (H : ℝ) : 0 < radius t R C H ∧ radius t R C H ≤ 1 := by
  have h₁ := D.denominator H
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := zero_lt_one.trans_le D.base
  have he : radPower t ≤ 0 := by
    unfold radPower growth
    linarith only [D.line.m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (momentOrder t)) D.line.x.le]
  exact ⟨div_pos (rpow_pos_of_pos h₃ _) h₂,
    (div_le_one h₂).mpr ((rpow_le_one_of_one_le_of_nonpos D.base he).trans h₁)⟩

theorem loss_budget (H : ℝ) {x : ℝ} (hx : |x| ≤ radius t R C H) :
    H^2*x^2*P.signal 0 0 ≤ R^(threshold t) := by
  have hr := D.base
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le (D.denominator H)
  have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hx'
  have hw : H^2*momentBudget t C ≤ widthCost t C H ^ 2 := by
    have he := D.denominator H
    have h : H^2*momentBudget t C ≤ widthCost t C H := by
      unfold widthCost
      linarith
    exact h.trans (by linarith only [sq_nonneg (widthCost t C H-1),he])
  have hs := D.all (j:=0) (Nat.zero_le _) 0
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (sq_nonneg H))
    (D.positive (Nat.zero_le _) 0)
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg H) (sq_nonneg _))).trans
  calc
    _ = (H^2*momentBudget t C/widthCost t C H^2)*R^(radPower t+radPower t+growth t) := by
      rw [radius,rpow_add hp,rpow_add hp]
      ring
    _ ≤ _ := (mul_le_of_le_one_left (rpow_pos_of_pos hp _).le
      ((div_le_one (pow_pos hq 2)).mpr hw)).trans
      (rpow_le_rpow_of_exponent_le hr (by
        unfold radPower threshold growth
        linarith only [D.line.m]))

end Data
end Trace

end PlanarPins
