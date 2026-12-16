import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Contraction of the linear, quadratic and quartic terms at the
two thresholds in characteristic two. Here s,t denote S⁴,T⁴ and
the initial displacement is represented modulo P by x s. -/
namespace QuinticScales

variable {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]

theorem sq (x y : R) : (x+y)^2=x^2+y^2 :=
  map_add (frobenius R 2) x y

theorem contractions (s t : I → R) (a b x F G M V Φ : R)
    (h₅ : (∑ i, s i^5) = 0)
    (h₄ : (∑ i, s i^4*t i)=(F*b)^4)
    (h₃ : (∑ i, s i^3*t i^2)=G^8)
    (h₂ : (∑ i, s i^2*t i^3)=M^4)
    (h₁ : (∑ i, s i*t i^4)=0)
    (v : V=M^2+F^2*a*b) (phi : Φ=a*G^8+b*V^2) :
    let p := fun i => a*s i+b*t i
    let j := x*b
    (∑ i, t i*(p i)^3*(x*s i))=j*Φ*a ∧
    (∑ i, s i*(p i)^3*(x*s i))=j*Φ*b ∧
    (∑ i, t i*(p i)^2*(x*s i)^2)=j^2*V^2 ∧
    (∑ i, s i*(p i)^2*(x*s i)^2)=j^2*G^8 ∧
    (∑ i, t i*(x*s i)^4)=j^4*F^4 ∧
    (∑ i, s i*(x*s i)^4)=0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = x*a^3*(∑ i, s i^4*t i) + x*a^2*b*(∑ i,s i^3*t i^2) +
          x*a*b^2*(∑ i,s i^2*t i^3) + x*b^3*(∑ i,s i*t i^4) := by
            simp only [Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ _ 2,sq]; ring
      _ = _ := by rw [h₄,h₃,h₂,h₁,phi,v,sq]; ring
  · calc
      _ = x*a^3*(∑ i,s i^5) + x*a^2*b*(∑ i,s i^4*t i) +
          x*a*b^2*(∑ i,s i^3*t i^2) + x*b^3*(∑ i,s i^2*t i^3) := by
            simp only [Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ _ 2,sq]; ring
      _ = _ := by rw [h₅,h₄,h₃,h₂,phi,v,sq]; ring
  · calc
      _ = x^2*a^2*(∑ i,s i^4*t i) + x^2*b^2*(∑ i,s i^2*t i^3) := by
            simp only [Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [sq]; ring
      _ = _ := by rw [h₄,h₂,v,sq]; ring
  · calc
      _ = x^2*a^2*(∑ i,s i^5) + x^2*b^2*(∑ i,s i^3*t i^2) := by
            simp only [Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [sq]; ring
      _ = _ := by rw [h₅,h₃]; ring
  · calc
      _ = x^4*(∑ i,s i^4*t i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h₄]; ring
  · calc
      _ = x^4*(∑ i,s i^5) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h₅,mul_zero]

end QuinticScales
