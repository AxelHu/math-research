import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
The small contact bands on the Fermat septic and the last
wild-index obstruction for a doubled star. The hypotheses are the
numerical outputs of the geometric arguments in the paper, not a
formalization of those arguments or of the exhaustive section test.
-/
namespace SepticQuadrics

/-- Total contacts, with Z nonnegative and at most 3e by definition. -/
theorem total (d t z e : ℤ)
    (hd : 14 ≤ d) (hu : d ≤ 17) (lo : 5 ≤ t) (hi : t ≤ 6)
    (planes : 2*d ≤ 6*t) (nz : 0 ≤ z) (hz : z ≤ 3*e) (eq : d = 4*e+t+z) :
    e = 2 ∧ t + z = d-8 := by omega

/-- Positive excess on an ordinary slope, using the corresponding cubic. -/
theorem large_contact (d t u z : ℤ)
    (hu : d ≤ 17) (ht : t ≤ 2) (hn : u ≥ 0)
    (hz : 1 ≤ z) (cut : 6*(u+7*z) + d-6*t ≤ 3*d) :
    u = 0 ∧ z = 1 ∧ t = 2 ∧ 15 ≤ d := by omega

theorem row_range (d t u z r : ℤ) (hd : 14 ≤ d) (hu : d ≤ 17)
    (small : t = 1 → d ≤ 15) (ht : 1 ≤ t) (ht' : t ≤ 2) (hr : 0 ≤ r) (hr' : r ≤ 8)
    (cut : z > 0 → u = 0) (hn : 0 ≤ u) (hz : 0 ≤ z) (row : 4*u+7*z+r=d-t) :
    1 ≤ u+z ∧ u+z ≤ 3 ∧ (u+z = 3 → z = 0) := by omega

/-- Order the three rows by decreasing eᵢ. -/
theorem rows (x y z : ℤ) (hx : x ≤ 3) (hz : 1 ≤ z)
    (xy : y ≤ x) (yz : z ≤ y) (sum : x+y+z = 6) :
    (x = 2 ∧ y = 2 ∧ z = 2) ∨ (x = 3 ∧ y = 2 ∧ z = 1) := by omega

theorem paired_bounds (t s z w m a : ℤ)
    (ht : t ≤ 2) (hs : s ≤ 2)
    (hz : 0 ≤ z) (hz' : z ≤ 2) (hw : 0 ≤ w) (hw' : w ≤ 2)
    (mn : 0 ≤ m) (mu : m ≤ t+s) (defn : a = m-(s+w-z)) :
    -4 ≤ a ∧ a ≤ 4 ∧ (z = 0 → a ≤ 2) := by omega

/-- For the uneven row pattern the intersection square gives a
congruence with only one root, impossible in the feasible interval. -/
theorem uneven (a b c E : ℤ) (ha : -4 ≤ a) (hb : -4 ≤ b)
    (r1 : a+b = -4) (r2 : c-a = 0)
    (sq : -7*E = 6*(a^2+b^2+c^2+8)) : False := by
  have hc : c = a := by omega
  have hb' : b = -4-a := by omega
  subst b
  subst c
  have h : a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem even (a E : ℤ) (ha : -4 ≤ a) (ha' : a ≤ 4)
    (sq : -7*E = 18*a^2) : a = 0 := by
  have h : a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨
      a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega

theorem excess_row (d t u z : ℤ)
    (sum : u+z = 2) (hz : 0 ≤ z) (cap : 7*z ≤ d-t)
    (cut : 0 < z → u = 0 ∧ t = 2) :
    z = 0 ∨ (z = 2 ∧ 16 ≤ d) := by omega

theorem band (d t x y z : ℤ) (lo : 5 ≤ t) (hi : t ≤ 6)
    (hd : 14 ≤ d) (hu : d ≤ 17) (planes : 2*d ≤ 6*t) (sum : t+x+y+z = d-8)
    (hx : x = 0 ∨ (x = 2 ∧ 16 ≤ d))
    (hy : y = 0 ∨ (y = 2 ∧ 16 ≤ d))
    (hz : z = 0 ∨ (z = 2 ∧ 16 ≤ d)) :
    (d = 14 ∧ t = 6 ∧ x+y+z = 0) ∨
    (d = 16 ∧ t = 6 ∧ x+y+z = 2) := by
  by_cases h : x+y+z = 0
  · exact Or.inl ⟨by omega, by omega, h⟩
  · have he : x+y+z = 2 := by omega
    exact Or.inr ⟨by omega, by omega, he⟩

/-- The local Newton polygon. Orders of the linear coefficient are
-6, -5, 0, 1; the constant coefficient has order in [0,2].
Missing coefficients can be assigned dummy orders in these ranges. -/
theorem wild_edge (e b r s : ℤ) (he : 1 ≤ e) (he' : e ≤ 2)
    (hr : r = -6 ∨ r = -5 ∨ r = 0 ∨ r = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 2)
    (edge : 6*e-b = r*e ∨ 2*(6*e-b) = s*e ∨ 6*e-b = (s-r)*e) :
    b+e ≠ 11 := by
  have H : e = 1 ∨ e = 2 := by omega
  rcases H with rfl | rfl <;> omega

theorem angular (e b : ℤ) (he : 1 ≤ e) (hb : e ≤ b)
    (cap : b+e ≤ 14) (tame : b+e ≠ 11) : (b+e)%11 ≠ 0 := by omega

/-- Projective square classes of quadrics, Burnside fixed point totals.
The S₄ cycle types are 1, 2, 2+2, 3, 4. -/
def geom (n : ℕ) := (11^n-1)/10

theorem burnside :
    geom 10 + 6*(geom 7+geom 3) + 3*(geom 6+geom 4)
    + 8*geom 4 + 6*(geom 3+geom 3) = 24*108582697 := by decide

end SepticQuadrics
