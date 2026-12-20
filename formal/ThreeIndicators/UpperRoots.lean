import ThreeIndicators.Clock
import ThreeIndicators.SharpFormula

/-! Newton's arithmetic mean gives an upper root and thus a lower bound
on the clock expression. -/

noncomputable section
namespace ThreeIndicators

def high (n k s m : ℝ) :=
  ((n*m)^2+6*n*m*s^2+(s^2)^2)/(4*k*s*(n*m+s^2))
def pairHigh (x y : ℝ) := high 2 (Real.sqrt 2) (x+y) (x^2+y^2)
def tripleHigh (x y z : ℝ) := high 3 (Real.sqrt 3) (x+y+z) (x^2+y^2+z^2)

def minorant (x y z : ℝ) : ℝ :=
  stages x y z (x+y+z) (x^2+y^2+z^2) (y^2+z^2) (z^2+x^2) (x^2+y^2)
    (tripleHigh x y z) (pairHigh y z) (pairHigh z x) (pairHigh x y)

variable {x y z n k s l m : ℝ}

theorem high_bound (hk : 0 < k) (hs : 0 < s) (hm : 0 < m) (hk₂ : k^2 = n) :
    Real.sqrt m ≤ high n k s m := by
  rw [high,le_div_iff₀ (by rw [← hk₂]; positivity),← hk₂,← sub_nonneg]
  have he : (k^2*m)^2+6*k^2*m*s^2+(s^2)^2 -
      Real.sqrt m * (4*k*s*(k^2*m+s^2)) = (k*Real.sqrt m-s)^4 := by
    have h := Real.sq_sqrt hm.le
    linear_combination -(k^4*(m+Real.sqrt m^2)+6*k^2*s^2-4*k^3*s*Real.sqrt m)*h
  rw [he]
  positivity

theorem high_le_newton (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (hm : 0 < m) :
    high n k s m ≤ (n*m+s^2)/(2*k*s) := by
  unfold high
  field_simp
  linarith only [sq_nonneg (n*m-s^2)]

theorem pair_high_bound (hx : 0 < x) (hy : 0 < y) : pairRoot x y ≤ pairHigh x y :=
  high_bound (by positivity) (by positivity) (by positivity) (Real.sq_sqrt (by norm_num))

theorem triple_high_bounds (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    tripleRoot x y z ≤ tripleHigh x y z ∧ 2*tripleHigh x y z ≤ 3*tripleRoot x y z := by
  have hl := tripleRoot_pos hx hy hz
  have he := tripleRoot_sq x y z
  have hn : tripleRoot x y z ≤ x+y+z := norm_le_sum hx hy hz
  have hp : x+y+z ≤ 3*tripleRoot x y z := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,he]
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have hr : 4 ≤ 3*Real.sqrt 3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · exact high_bound (by positivity) (by positivity) (by positivity) (Real.sq_sqrt (by norm_num))
  · have hh : tripleHigh x y z ≤ (3*(x^2+y^2+z^2)+(x+y+z)^2)/(2*Real.sqrt 3*(x+y+z)) :=
      high_le_newton (by positivity) (by positivity) (by positivity) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_right hr (mul_pos hl (add_pos (add_pos hx hy) hz)).le,he]

theorem pair_sum_bound (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    tripleRoot x y z ≤ pairRoot z x + pairRoot x y := by
  have ha := pairRoot_pos hz hx
  have hb := pairRoot_pos hx hy
  rw [← sq_le_sq₀ (tripleRoot_pos hx hy hz).le (by positivity),add_sq,
    tripleRoot_sq,pairRoot_sq,pairRoot_sq]
  nlinarith only [sq_nonneg x,mul_pos ha hb]

end ThreeIndicators
