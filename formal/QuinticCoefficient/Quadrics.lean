import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The regular determinant in §2 and the two leading terms at
a double zero in §3. The determinant is checked for the 12 minor;
relabel the coordinates to use any pivot. -/
namespace QuinticCoefficient
variable {R : Type*} [CommRing R]

def quad (a b c d e f : R) := a*f-b*e+c*d

def pol (a b c d e f A B C D E F : R) :=
  a*F+A*f-b*E-B*e+c*D+C*d

theorem polarization (a b c d e f A B C D E F : R)
    (q0 : quad a b c d e f = 0) (q1 : quad A B C D E F = 0) :
    quad (A-a) (B-b) (C-c) (D-d) (E-e) (F-f) = -pol a b c d e f A B C D E F := by
  unfold quad pol at *
  linear_combination q0 + q1

/-- The wedge of the two inputs has coordinates (F,-E,D,C,-B,A);
these are the complementary minors of the unperturbed plane. -/
theorem contracted (a b c d e f A B C D E F y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : R)
    (h : pol a b c d e f A B C D E F = 0)
    (h₁ : y₁*z₂-y₂*z₁ = F) (h₂ : y₁*z₃-y₃*z₁ = -E)
    (h₃ : y₁*z₄-y₄*z₁ = D) (h₄ : y₂*z₃-y₃*z₂ = C)
    (h₅ : y₂*z₄-y₄*z₂ = -B) (h₆ : y₃*z₄-y₄*z₃ = A) :
    (a*y₂+b*y₃+c*y₄)*(-a*z₁+d*z₃+e*z₄) -
    (-a*y₁+d*y₃+e*y₄)*(a*z₂+b*z₃+c*z₄) = -A*quad a b c d e f := by
  unfold quad pol at *
  linear_combination a^2*h₁ + a*b*h₂ + a*c*h₃ + a*d*h₄ + a*e*h₅ +
    (b*e-c*d)*h₆ + a*h

variable [CharP R 2]
theorem sq (x y : R) : (x+y)^2=x^2+y^2 :=
  map_add (frobenius R 2) x y

theorem sixteenth (x y : R) : (x+y)^16=x^16+y^16 := by
  rw [show (16 : ℕ) = 2*2*2*2 by decide]; simp only [pow_mul, sq]

theorem double_first (a c x z : R) :
    (1+x^5+z^5)^2*a^16 + x^4*(a^8*x^3*(1+x^5)+c^8*(z^8+z^3))^2 =
    a^16*(1+x^5)^4 + z^6*(z^4*a^16+x^4*c^16*(z^10+1)) := by
  rw [sq (1+x^5),sq (a^8*x^3*(1+x^5)),mul_pow (c^8) _ 2,mul_pow (a^8*x^3) _ 2,sq (z^8),
      show (1+x^5)^4=((1+x^5)^2)^2 by ring,sq 1 (x^5),sq (1^2)]
  have h₂ : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination (x^10*a^16)*h₂

theorem double_second (a c x z : R) :
    (1+x^5+z^5)^2*(a*x+c*z)^16 + (a^8*x^3*(1+x^5)+c^8*(z^8+z^3))^2 =
    a^16*x^6*(1+x^5)^4 +
      z^6*(z^4*(a*x)^16 + (1+x^5+z^5)^2*c^16*z^10+c^16*(z^10+1)) := by
  rw [sixteenth,sq (1+x^5),sq (a^8*x^3*(1+x^5)),mul_pow (c^8) _ 2,mul_pow (a^8*x^3) _ 2,sq (z^8),
      show (1+x^5)^4=((1+x^5)^2)^2 by ring,sq 1 (x^5),sq (1^2)]
  have h₂ : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination (x^16*a^16)*h₂

end QuinticCoefficient
