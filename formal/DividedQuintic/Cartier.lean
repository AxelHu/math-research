import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Extraction of the third exponent class. The two scalar rules for
binary coefficient extraction are hypotheses. -/

namespace DividedQuintic
variable {F : Type*} [Field F] [CharP F 2]

structure Odd (F : Type*) [Field F] (t : F) where
  take : F → F
  split : ∀ x : F, ∃ a, x = a^2 + t * (take x)^2
  on_pair : ∀ a b : F, take (a^2 + t * b^2) = b

namespace Odd
variable {t : F} (L : Odd F t)

def third (x : F) : F := L.take (L.take x)

theorem twice (x y : F) : (x+y)^2 = x^2+y^2 := by
  exact map_add (frobenius F 2) x y

omit [CharP F 2] in
theorem scaling (x y : F) : L.take (x^2*y) = x*L.take y := by
  obtain ⟨a, ha⟩ := L.split y
  have e : x^2*y = (x*a)^2 + t * (x*L.take y)^2 := by
    conv_lhs => rw [ha]
    ring
  rw [e, L.on_pair]

omit [CharP F 2] in
theorem third_scaling (x y : F) : L.third (x^4*y) = x*L.third y := by
  unfold third
  rw [show x^4 = (x^2)^2 by ring, L.scaling, L.scaling]

/-- In θ = J² (α G⁸ + β V²) the β-coordinate kills the entire V term. -/
theorem beta_pick {a b d j : F} (K : F)
    (prod : a*b = K^2 + t*j^2)
    (theta G V : F) (eqn : theta = j^2*(a*G^8 + b*V^2)) :
    L.third (b*theta*d^2) = j*G^2*L.take d := by
  have e : b*theta*d^2 =
      (j*d*(K*G^4+b*V))^2 + t*(j^2*G^4*d)^2 := by
    rw [eqn, mul_pow (j*d), twice]
    calc
      _ = (j*d)^2*(a*b*G^8 + (b*V)^2) := by ring
      _ = _ := by rw [prod]; ring
  rw [third, e, L.on_pair, show j^2*G^4*d=(j*G^2)^2*d by ring, L.scaling]

theorem extract {a b d j : F} (K : F) (prod : a*b = K^2+t*j^2)
    (hj : j ≠ 0) (theta G V : F) (eqn : theta = j^2*(a*G^8+b*V^2))
    (hg : G ≠ 0) (zero : L.third (b*theta*d^2) = 0) :
    ∃ w : F, d^2 = w^4 := by
  rw [L.beta_pick K prod theta G V eqn] at zero
  have h0 := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero hj (pow_ne_zero 2 hg))
  obtain ⟨x,hx⟩ := L.split d
  rw [h0] at hx
  refine ⟨x,?_⟩
  rw [hx]
  ring

/-- Given the square ratios c_i/θ = d_i² and the two extracted
columns, recover the projective ratio c_1:c_2 = p⁴:q⁴. -/
theorem ratio {a b j : F} (K : F) (prod : a*b = K^2+t*j^2)
    (hj : j ≠ 0) (theta G V : F) (eqn : theta = j^2*(a*G^8+b*V^2))
    (hg : G ≠ 0) (c₁ c₂ d₁ d₂ p q : F)
    (h₁ : c₁ = theta*d₁^2) (h₂ : c₂ = theta*d₂^2)
    (zero₁ : L.third (b*c₁) = 0) (zero₂ : L.third (b*c₂) = 0)
    (col₁ : L.third (a*c₁) = p) (col₂ : L.third (a*c₂) = q) :
    c₁*q^4 = c₂*p^4 := by
  rw [h₁, ← mul_assoc] at zero₁
  rw [h₂, ← mul_assoc] at zero₂
  obtain ⟨u,hu⟩ := L.extract K prod hj theta G V eqn hg zero₁
  obtain ⟨v,hv⟩ := L.extract K prod hj theta G V eqn hg zero₂
  rw [hu] at h₁
  rw [hv] at h₂
  rw [h₁, show a*(theta*u^4)=u^4*(a*theta) by ring, L.third_scaling] at col₁
  rw [h₂, show a*(theta*v^4)=v^4*(a*theta) by ring, L.third_scaling] at col₂
  rw [h₁,h₂,← col₁,← col₂]
  ring

end Odd
end DividedQuintic
