import LinearRate.Scalar

/-! The polynomial support needed for the small-potential estimate.
Only weights between eight ninths and one occur at real endpoints. -/

noncomputable section

namespace LinearRate

def lambda : ℝ := 2 * Real.sqrt 2 / 3

def lowValue (x : ℝ) : ℝ := lambda * x^3 - x^4/2

def lowSlope (x : ℝ) : ℝ := Real.sqrt 2 * x - x^2

theorem lambda_bounds : 15/16 ≤ lambda ∧ lambda ≤ 17/18 := by
  unfold lambda
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith only [hs, Real.sqrt_nonneg 2]

theorem low_support {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hy : 0 ≤ y) (hy' : y ≤ 17/16) :
    lowValue x + lowSlope x * (y^2-x^2) ≤ lowValue y := by
  have he : 0 ≤ lambda * (y+x/2) - (y+x)^2/2 := by
    have hc := mul_le_mul_of_nonneg_right lambda_bounds.1 (show 0 ≤ y+x/2 by positivity)
    linarith only [hc, hx, hy, mul_le_mul_of_nonneg_right hx' hx,
      mul_le_mul_of_nonneg_right hx' hy, mul_le_mul_of_nonneg_right hy' hx,
      mul_le_mul_of_nonneg_right hy' hy]
  have hh := mul_nonneg (sq_nonneg (y-x)) he
  unfold lowValue lowSlope lambda at *
  linarith only [hh]

theorem optimized_cost {a w c y : ℝ} (hy : 0 ≤ y) (ha : w*y^2 = a)
    (hc : ∀ t : ℝ, 0 ≤ t → t*a - w*t^3/6 ≤ c) :
    w * lambda * y^3 ≤ c := by
  have ht := hc (Real.sqrt 2 * y) (by positivity)
  have he : (Real.sqrt 2 * y)^3 = 2 * Real.sqrt 2 * y^3 := by
    rw [mul_pow, pow_succ (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← ha, he] at ht
  unfold lambda
  linarith only [ht]

theorem weighted_support {a w c x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : 8/9 ≤ w) (hw' : w ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hc : ∀ t : ℝ, 0 ≤ t → t*a - w*t^3/6 ≤ c) :
    w * lowValue x + lowSlope x * (a - w*x^2) ≤ c - a^2/2 := by
  let y := root w a
  have hw0 : 0 < w := by linarith only [hw]
  have hy : 0 ≤ y := root_nonneg _ _
  have he : w*y^2 = a := root_value hw0 ha
  have hy' : y ≤ 17/16 := by
    have hu := mul_le_mul_of_nonneg_right hw (sq_nonneg y)
    nlinarith only [hu, he, ha', hy]
  have ht := mul_le_mul_of_nonneg_left (low_support hx hx' hy hy') hw0.le
  have ho := optimized_cost hy he hc
  have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw0.le hw') (pow_nonneg hy 4)
  rw [← he]
  unfold lowValue at ht ⊢
  linarith only [ht, ho, hb]

theorem low_reciprocal {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (1 - lambda*x + x^2/2) * (3 + Real.sqrt 2 * x)^2 ≤ 9 := by
  have hp : -1/6 + 5*lambda*x/18 + x^2/9 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right lambda_bounds.2 hx, hx',
      mul_le_mul_of_nonneg_right hx' hx]
  have he : (1 - lambda*x + x^2/2) * (3 + Real.sqrt 2 * x)^2 - 9 =
      9*x^2 * (-1/6 + 5*lambda*x/18 + x^2/9) := by
    unfold lambda
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ _ 2, h2]
    have h4 : Real.sqrt 2 ^ 2 * x^2 = 2 * x^2 := by rw [h2]
    have h5 : Real.sqrt 2 ^ 3 * x^3 = 2 * Real.sqrt 2 * x^3 := by rw [h3]
    have h6 : Real.sqrt 2 ^ 2 * x^4 = 2 * x^4 := by rw [h2]
    linarith only [h4, h5, h6]
  exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp))

end LinearRate
