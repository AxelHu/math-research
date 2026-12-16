import Mathlib.Data.Nat.Basic

/-! Degree bookkeeping. These inputs come from the syzygy and
polar arguments; this file does not take a parametrization as input. -/

namespace QuinticTangents

theorem parity_cost {E x y a b : ℕ}
    (hx : E ≤ 2*x) (hy : E+1 ≤ 2*y)
    (ha : a ≤ x) (hb : b ≤ y) (ht : a+b ≤ E) :
    (a < x ∧ 2*a ≤ E) ∨ (b < y ∧ 2*b ≤ E) := by
  omega

theorem cross_cut {d H c n E : ℕ}
    (h : 20*d + 3*E < 6*H) (size : 2*n + 4*c ≤ 4*d + E) :
    2*c+d+2*n < 2*H-d := by
  omega

theorem small_column {d H y a E : ℕ}
    (h : 20*d + 3*E < 6*H) (order : 2*a ≤ d) :
    2*(2*a+d)+E < 2*(H-(d-y)) := by
  omega

theorem ordinary_case {d H y a E : ℕ}
    (cost : 2*H+2*y+4*a ≤ 8*d + E)
    (wedge : d ≤ 3*a+y) : 6*H ≤ 20*d + 3*E := by
  omega

theorem four_cut {d b H y a E : ℕ}
    (h : 20*d + 3*E < 6*H) (ab : a+b = d) (lcm : y ≤ a) :
    2*(2*b+d)+E < 2*(H-y) := by
  omega

theorem common_zero {dv dg db dd d₂ d₃ : ℕ} (b : 0 < db)
    (jump : dv < dd → d₃ < d₂)
    (equal : 0 < d₂ → 0 < d₃ → dv = dg)
    (third : d₃ = dv+2*dg+db)
    (quartic : 2*dv < d₂ → 3*dv < d₃ → False) :
    dd ≤ dv := by
  apply le_of_not_gt
  intro bad
  have h := jump bad
  have g := equal (by omega) (by omega)
  exact quartic (by omega) (by omega)

theorem four_case {d H y E : ℕ}
    (yz : 2*y ≤ d) (gcd : 2*H ≤ E + 12*y) : 6*H ≤ 20*d + 3*E := by
  omega

theorem two_cut {d b H y a j E : ℕ}
    (h : 20*d + 3*E < 6*H) (ab : a+b = d) (ja : j ≤ a)
    (content : d + 4*j = 4*y + a) :
    2*(2*b+d)+E < 2*(H-y) := by
  omega

theorem two_case {d H y a j E : ℕ}
    (content : d + 4*j = 4*y + a) (ja : j ≤ a)
    (height : H+15*j ≤ 16*y) (factor : 20*y ≤ E + 22*j) :
    6*H ≤ 20*d + 3*E := by
  omega

/-- The common numerical implication after the two support calculations. -/
theorem degree_bound {d m H y a D E : ℕ}
    (deg : m = 4*d+D) (fifth : H ≤ 5*d)
    (yz : 2*y ≤ d)
    (obstruction : 20*d + 3*E < 6*H →
      (2*H+2*y+4*a ≤ 8*d+E ∧ d ≤ 3*a+y) ∨
      2*H ≤ E+12*y ∨
      ∃ j : ℕ, d+4*j = 4*y+a ∧ j ≤ a ∧ H+15*j ≤ 16*y ∧ 20*y ≤ E+22*j) :
    (E = D → 6*H ≤ 5*m) ∧ (E = 2*D → 17*H ≤ 15*m) := by
  have h : 6*H ≤ 20*d+3*E := by
    apply le_of_not_gt
    intro bad
    rcases obstruction bad with ⟨cost, wedge⟩ | gcd | ⟨j, content, ja, height, factor⟩
    · exact (not_le.mpr bad) (ordinary_case cost wedge)
    · exact (not_le.mpr bad) (four_case yz gcd)
    · exact (not_le.mpr bad) (two_case content ja height factor)
  omega

end QuinticTangents
