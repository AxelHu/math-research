import PlanarPins.HighOrder

/-! A power bound with its explicit multiplicative constant and admissible base. -/

noncomputable section
open Finset Real
open scoped Classical

namespace PlanarPins


structure Scale (R C e x : ℝ) : Prop where
  base : 1 ≤ R
  pos : 0 ≤ x
  bound : x ≤ C * R^e

namespace Scale

variable {R C D e f x y : ℝ} (h : Scale R C e x)
include h

theorem exponent (hf : e ≤ f) : Scale R C f x := by
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (h.pos.trans h.bound)
    (rpow_pos_of_pos (zero_lt_one.trans_le h.base) e)
  exact ⟨h.base,h.pos,h.bound.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.base hf) hc)⟩

theorem mul (k : Scale R D f y) : Scale R (C*D) (e+f) (x*y) := by
  refine ⟨h.base,mul_nonneg h.pos k.pos,?_⟩
  rw [rpow_add (zero_lt_one.trans_le h.base),mul_mul_mul_comm]
  exact mul_le_mul h.bound k.bound k.pos (h.pos.trans h.bound)

theorem add (k : Scale R D e y) : Scale R (C+D) e (x+y) := by
  exact ⟨h.base,add_nonneg h.pos k.pos,by rw [add_mul];exact add_le_add h.bound k.bound⟩

theorem sq : Scale R (C*C) (e+e) (x^2) := by rw [pow_two]; exact h.mul h

theorem smaller (hy : 0 ≤ y) (hy' : y ≤ x) : Scale R C e y := ⟨h.base,hy,hy'.trans h.bound⟩

theorem shift (z : ℝ) : Scale R C (e+z) (x*R^z) := by
  have hr := zero_lt_one.trans_le h.base
  exact ⟨h.base,mul_nonneg h.pos (rpow_pos_of_pos hr _).le,
    by
      rw [rpow_add hr,←mul_assoc]
      exact mul_le_mul_of_nonneg_right h.bound (rpow_pos_of_pos hr _).le⟩

theorem lower (z : ℝ) : Scale R C (e-z) (x/R^z) := by
  simpa only [sub_eq_add_neg,rpow_neg (zero_lt_one.trans_le h.base).le,div_eq_mul_inv] using
    h.shift (-z)

omit h in
theorem constant (hr : 1 ≤ R) (hc : 0 ≤ C) : Scale R C 0 C :=
  ⟨hr,hc,by rw [rpow_zero,mul_one]⟩

omit h in
theorem power (hr : 1 ≤ R) (z : ℝ) : Scale R 1 z (R^z) :=
  ⟨hr,(rpow_pos_of_pos (zero_lt_one.trans_le hr) _).le,by rw [one_mul]⟩

end Scale

end PlanarPins
