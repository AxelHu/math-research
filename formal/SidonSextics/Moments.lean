import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Polynomial identities for the two moving fields and the exceptional divisors. -/

namespace SidonSextics

section
variable {K : Type*} [CommRing K]

/-- Twice the coefficient A. -/
def syzA (x y z w : K) :=
  3*(z^2+w^2) - ((x+y)^2 + (x+y)*(z+w) + (z+w)^2)

/-- Twice the coefficient B. -/
def syzB (x y : K) := 3*(x+y)

/-- The coefficient-free cubic relation. -/
theorem cubic_field (x y z w : K) :
    2*(x^3+y^3-z^3-w^3) =
      syzA x y z w * (x+y-z-w) + syzB x y * (x^2+y^2-z^2-w^2) := by
  unfold syzA syzB
  ring

theorem critical_pair (x y t : K) :
    6*t^2 - 2*syzB x y*t - syzA x y x y = 6*(t-x)*(t-y) := by
  unfold syzA syzB
  ring

/-- Sum of sixth powers written in elementary symmetric functions. -/
def sixth (u v : K) := u^6 - 6*u^4*v + 9*u^2*v^2 - 2*v^3

def third (u v : K) := u^3 - 3*u*v

theorem pair_sums (x y : K) :
    sixth (x+y) (x*y) = x^6+y^6 ∧ third (x+y) (x*y) = x^3+y^3 := by
  unfold sixth third
  constructor <;> ring

theorem third_linear (a x y : K) :
    third (2*a + x) (a^2+y) =
      third (2*a) (a^2) + (9*a^2*x - 6*a*y) + x^2*(6*a + x) - 3*x*y := by
  unfold third
  ring

theorem sixth_linear (a x y : K) :
    sixth (2*a+x) (a^2+y) = sixth (2*a) (a^2) + (36*a^5*x - 30*a^4*y) +
      x^2 * (105*a^4 + 112*a^3*x + 54*a^2*x^2 + 12*a*x^3 + x^4) -
      x*y * (120*a^3 + 126*a^2*x + 48*a*x^2 + 6*x^3) +
      y^2 * (30*a^2 + 36*a*x + 9*x^2 - 2*y) := by
  unfold sixth
  ring

theorem jacobian_equal (a : K) :
    9*a^2*(-30*a^4) - (-6*a)*(36*a^5) = -54*a^6 := by ring

theorem jacobian_distinct (a b : K) :
    6*a^5*(3*b^2) - 6*b^5*(3*a^2) = 18*a^2*b^2*(a^3-b^3) := by ring

end

theorem no_real_zero {x y : ℝ} (h : x^2 + x*y + y^2 = 0) :
    x = 0 ∧ y = 0 := by
  have p : x^2 + y^2 ≤ 0 := by linarith [sq_nonneg (x+y)]
  exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩

end SidonSextics
