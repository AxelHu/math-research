import SharpRemainder.Higher

/-! One step of the correction dynamics in actual masses.
The symmetric coefficients f and g include the diffuse component. -/

noncomputable section
namespace SharpRemainder

structure Data where
  a : ℝ
  s : ℝ
  H : ℝ
  E : ℝ
  F : ℝ
  G : ℝ
  ha : 0 < a
  hs : 0 ≤ s
  hH : 0 ≤ H
  hH' : 1-s ≤ H
  hE : 0 ≤ E
  hE' : 2*E ≤ s^2
  hF : 0 ≤ F
  hG : 0 ≤ G
  htriple : (s-2)*E ≤ 3*F
  hfirst : 2*first s H ≤ E

namespace Data

def b (x : Data) := x.a*x.s
def r (x : Data) := x.a+x.b
def e (x : Data) := x.a^2*x.E
def f (x : Data) := x.a^3*x.F
def g (x : Data) := x.a^4*x.G
def P (x : Data) := x.a*x.H
def A (x : Data) := x.a*first x.s x.H
def B (x : Data) := x.e/3+x.A*(x.b-x.a+2*x.A)/6
def p (x : Data) := 2*x.a*x.b+2*x.e
def quartic (x : Data) := x.a^4 * leading x.s x.E x.H x.F x.G

variable (x : Data)

theorem b_nonneg : 0 ≤ x.b := mul_nonneg x.ha.le x.hs
theorem e_nonneg : 0 ≤ x.e := mul_nonneg (sq_nonneg _) x.hE
theorem f_nonneg : 0 ≤ x.f := mul_nonneg (pow_nonneg x.ha.le _) x.hF
theorem P_nonneg : 0 ≤ x.P := mul_nonneg x.ha.le x.hH
theorem r_nonneg : 0 ≤ x.r := add_nonneg x.ha.le x.b_nonneg
theorem p_nonneg : 0 ≤ x.p := by
  have := x.b_nonneg
  have := x.ha
  have := x.e_nonneg
  unfold p
  positivity

theorem A_nonneg : 0 ≤ x.A := by
  apply mul_nonneg x.ha.le
  unfold first
  linarith [x.hH']

theorem P_lower : x.a-x.b ≤ x.P := by
  unfold P b
  linarith [mul_le_mul_of_nonneg_left x.hH' x.ha.le]

theorem e_upper : 2*x.e ≤ x.b^2 := by
  unfold e b
  linarith [mul_le_mul_of_nonneg_left x.hE' (sq_nonneg x.a)]

theorem quartic_lower :
    11/54 * (x.r^2*x.e + 2*x.r*x.p*x.A) ≤ x.quartic := by
  have h := leading_lower x.hs x.hE x.hH x.hH' x.hF x.htriple x.hG x.hfirst
  unfold quartic
  convert mul_le_mul_of_nonneg_left h (pow_nonneg x.ha.le 4) using 1
  unfold envelope r p A b e
  ring

end Data

end SharpRemainder
