import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The quartic lifting defect and its elementary characteristic-two factors. -/

namespace QuinticTangents
variable {R : Type*} [CommRing R]

def e₂ (a b c d : R) := a*b + a*c + a*d + b*c + b*d + c*d
def e₃ (a b c d : R) := a*b*c + a*b*d + a*c*d + b*c*d

/-- The defect of taking a fourth power modulo four. -/
theorem quartic (a b c d : R) :
    (a+b+c+d)^4 = (a^4+b^4+c^4+d^4) + 2 * e₂ a b c d ^ 2 +
      4 * ((a+b+c+d)^2 * e₂ a b c d - e₂ a b c d ^ 2 -
        (a+b+c+d)*e₃ a b c d + a*b*c*d) := by
  unfold e₂ e₃
  ring

/-- Orthogonality and the mixed coefficient in the line calculation. -/
theorem line_det [IsDomain R] {a b c d : R}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a^4*b = c^4*d) (h₂ : a^3*b^2 = c^3*d^2) : a*d = b*c := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 ha) hb)
  linear_combination d*h₁ - c*h₂

variable [CharP R 2]
open scoped CharTwo

theorem polar (a b c d w x y z : R) (h : a+b+c+d = 0) :
    e₂ (a+w) (b+x) (c+y) (d+z) =
      e₂ a b c d + e₂ w x y z + (a*w+b*x+c*y+d*z) := by
  have two := CharTwo.two_eq_zero (R := R)
  unfold e₂
  linear_combination (w+x+y+z)*h - (a*w+b*x+c*y+d*z)*two

theorem power_three {a b c d : R} (h : a+b+c+d = 0) :
    a^3+b^3+c^3+d^3 = e₃ a b c d := by
  have id : a^3+b^3+c^3+d^3 =
      (a+b+c+d)*((a+b+c+d)^2-3*e₂ a b c d)+3*e₃ a b c d := by
    unfold e₂ e₃
    ring
  rw [id, h]
  simp

theorem power_five {a b c d : R} (h : a+b+c+d = 0) :
    a^5+b^5+c^5+d^5 = e₂ a b c d * e₃ a b c d := by
  have id : a^5+b^5+c^5+d^5 =
      (a+b+c+d)*((a+b+c+d)^4 - 5*(a+b+c+d)^2*e₂ a b c d +
        5*(a+b+c+d)*e₃ a b c d +5*e₂ a b c d^2 -5*a*b*c*d)
        -5*e₂ a b c d * e₃ a b c d := by
    unfold e₂ e₃
    ring
  rw [id, h]
  simp

theorem translate_two {a b c d : R} (x : R) (h : a+b+c+d = 0) :
    e₂ (a+x) (b+x) (c+x) (d+x) = e₂ a b c d := by
  have two := CharTwo.two_eq_zero (R := R)
  unfold e₂
  linear_combination 3*x*h + 3*x^2*two

theorem translate_three {a b c d : R} (x : R) (h : a+b+c+d = 0) :
    e₃ (a+x) (b+x) (c+x) (d+x) = e₃ a b c d := by
  have two := CharTwo.two_eq_zero (R := R)
  unfold e₃
  linear_combination 3*x^2*h + (2*x^3+x*(a*b+a*c+a*d+b*c+b*d+c*d))*two

theorem all_equal [IsDomain R] {a b c d : R} (h : a+b+c+d = 0)
    (h₂ : e₂ a b c d = 0) (h₃ : e₃ a b c d = 0) : a = b ∧ b = c ∧ c = d := by
  have eq : ∀ x : R, (x+a)*(x+b)*(x+c)*(x+d) = x^4 + a*b*c*d := by
    intro x
    unfold e₂ at h₂
    unfold e₃ at h₃
    linear_combination x^3*h + x^2*h₂ + x*h₃
  have fa := eq a
  have fb := eq b
  have fc := eq c
  have fd := eq d
  simp only [CharTwo.add_self_eq_zero, mul_zero, zero_mul, eq_comm (a := (0 : R)), CharTwo.add_eq_zero] at fa fb fc fd
  have inj : ∀ x y : R, x^4 = y^4 → x = y := by
    intro x y hxy
    have hz : (x+y)^4 = 0 := by
      rw [show 4 = 2*2 by decide, pow_mul, CharTwo.add_sq, CharTwo.add_sq,
        ← pow_mul, ← pow_mul, ← hxy, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  exact ⟨inj _ _ (fa.trans fb.symm), inj _ _ (fb.trans fc.symm), inj _ _ (fc.trans fd.symm)⟩

def factor (x y : R) := x^10+x^5*y^5+y^10

theorem two_support (x y : R) :
    (x^5+y^5)^3*x + x*y*factor x y*y^4 = x^16 := by
  have two := CharTwo.two_eq_zero (R := R)
  unfold factor
  linear_combination (2*x^11*y^5 + 2*x^6*y^10 + x*y^15)*two

theorem two_pairing (x y : R) :
    x^16*y + y^16*x = x*y*(x^5+y^5)*factor x y := by
  have two := CharTwo.two_eq_zero (R := R)
  unfold factor
  linear_combination -(x^11*y^6 + x^6*y^11)*two

end QuinticTangents
