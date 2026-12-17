import QuinticCoefficient

/-! Independent checkpoints. In the last statement FlagData refers to a
finite list of order conditions, not a parametrization of a curve. -/
namespace QuinticCoefficientChecks
open QuinticCoefficient
variable {I : Type*} [Fintype I]

theorem wedge {R : Type*} [CommRing R] (a b c d e f A B C D E F y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : R)
    (h : pol a b c d e f A B C D E F = 0)
    (h₁ : y₁*z₂-y₂*z₁ = F) (h₂ : y₁*z₃-y₃*z₁ = -E)
    (h₃ : y₁*z₄-y₄*z₁ = D) (h₄ : y₂*z₃-y₃*z₂ = C)
    (h₅ : y₂*z₄-y₄*z₂ = -B) (h₆ : y₃*z₄-y₄*z₃ = A) :
    (a*y₂+b*y₃+c*y₄)*(-a*z₁+d*z₃+e*z₄) -
    (-a*y₁+d*y₃+e*y₄)*(a*z₂+b*z₃+c*z₄) = -A*quad a b c d e f :=
  contracted a b c d e f A B C D E F y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ h h₁ h₂ h₃ h₄ h₅ h₆

theorem meromorphic {m d H : ℤ} (J E : I → ℤ)
    (num : m+4*d < 2*H)
    (degreeJ : ∑ i, J i = 2*H-4*d)
    (degreeE : ∑ i, E i = 2*m)
    (reg : ∀ i, 0 ≤ E i)
    (van : ∀ i, 0 < J i → 2*J i ≤ E i) : False :=
  rank_one J E num degreeJ degreeE reg van

theorem two_orders (s v f n B C₁ C₂ : ℤ) (hn : 0 < n)
    (hs : 0 < s) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (cap : n ≤ 24*s+4*v+2*f)
    (beta : min (16*s+6*v) n ≤ B)
    (u : min (16*s+2*f) n ≤ C₁)
    (w : min (16*s+2*f+6*v) n ≤ C₂) :
    2*n-C₁-C₂ ≤ B :=
  high_full s v f n B C₁ C₂ hn hs hv hf cap beta u w

theorem contraction (s v n b C₁ : ℤ)
    (hs : 0 < s) (hv : 0 < v)
    (cap : n ≤ 24*s+4*v) (le : n ≤ 16*s+6*v)
    (cut : v ≤ b) (u : min (16*s) n ≤ C₁) :
    n-C₁ ≤ 4*(s+v)+b :=
  high_missing s v n b C₁ hs hv cap le cut u

theorem finite_check {h H m m₀ : ℤ}
    (nonneg : 0 ≤ m₀) (loss : m₀ ≤ m) (wr : 2*h ≤ 3*m)
    (data : h < 2*H → m+m₀ < 2*H → m ≤ H+1 → FlagData m H m₀ I) :
    H ≤ m ∧ (m=H → m₀=m) ∧ (m=H+1 → 4 ≤ H → H-1 ≤ m₀) :=
  certificate nonneg loss wr data

end QuinticCoefficientChecks
