import ReflectedPins.TwoMeasures

/-! Compute the linear and constant parts of the shear error at a fixed relative column budget. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

variable {n p K : ℕ} {d E t ε w : ℝ} (A : Plan 1 1 d (1-d))

def reserveRate (p K : ℕ) (ε t : ℝ) :=
  p*(patchCost 1 A.δ+(A.constant+3)*(1/(K:ℝ)+t/ε)) + ε + d*p

def reserveFactor (p K : ℕ) (ε t : ℝ) :=
  p*((A.constant+3)*(1+K+K*((1:ℝ)+p)/ε)+2/t+2/ε)+6

theorem factor_positive (he : 0 < ε) (ht : 0 < t) (p K : ℕ) :
    0 < reserveFactor A p K ε t := by
  have := A.constant_pos
  unfold reserveFactor
  positivity

theorem turn_affine (he : 0 < ε) (hE : 1 ≤ E) (n p K : ℕ) (t : ℝ) :
    turnCost n p K E (t*n) ε ≤
      (1/(K:ℝ)+t/ε)*n+(1+K+K*((1:ℝ)+p)/ε)*E := by
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) p))) he.le
  unfold turnCost
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,hE,mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α:=ℝ) K)]

theorem relative_bill {E t : ℝ} (hn : 0 < (n:ℝ)) :
    2*E*n/(t*n) = 2/t*E := by
  rw [mul_div_mul_right _ _ hn.ne']
  ring

theorem reserve_affine (he : 0 < ε) (hE : 1 ≤ E) (hn : 0 < (n:ℝ)) (p K : ℕ) (t : ℝ) :
    reserve A n p K E (t*n) ε ≤
      reserveRate A p K ε t*n+reserveFactor A p K ε t*E := by
  have hh := mul_le_mul_of_nonneg_left (turn_affine he hE n p K t)
    (by linarith only [A.constant_pos] : 0 ≤ A.constant+3)
  have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p)
  unfold reserve debt layerLoss Plan.cost reserveRate reserveFactor
  rw [relative_bill hn]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

end Shear

end ReflectedPins
