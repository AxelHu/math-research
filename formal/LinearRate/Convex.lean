import ChainDynamics.Step

/-! A polynomial proof of the local inequality and the supporting-line
estimate for the convex decrement. No regularity argument is needed. -/

noncomputable section

namespace LinearRate

def bend (s : ℝ) : ℝ := s - 9*s/(3 + Real.sqrt s)^2

def slope (s : ℝ) : ℝ := 1 - 27/(3 + Real.sqrt s)^3

def localCost (u v : ℝ) : ℝ :=
  2 * Real.sqrt 2 / 3 * (u * Real.sqrt u + v * Real.sqrt v) - (u-v)^2 / 2

def normalized (y t : ℝ) : ℝ :=
  Real.sqrt 2 / 3 * (t * (3 - t^2)) - y / 2 * (t^2 * (2 - t^2))

theorem normalized_zero {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ Real.sqrt 2) :
    2/3 ≤ normalized 0 t := by
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 ≤ t^2 + Real.sqrt 2 * t - 1 := by
    have hp : 0 ≤ t := by linarith only [ht]
    nlinarith only [ht, mul_nonneg hr hp, sq_nonneg (t-1)]
  have hb := mul_nonneg (sub_nonneg.mpr ht') ha
  have hc : Real.sqrt 2 ≤ t * (3-t^2) := by
    have hh : Real.sqrt 2 ^ 2 * t = 2*t := by rw [hr2]
    linarith only [hb, hh]
  unfold normalized
  linarith only [hr2, mul_le_mul_of_nonneg_left hc hr]

theorem normalized_one {t : ℝ} (ht : 1 ≤ t) :
    7/16 < normalized 1 t := by
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 ≤ 3/2 := by nlinarith only [hr, hr2]
  have h2 : 45/32 < Real.sqrt 2 := by nlinarith only [hr, hr2]
  have hc : 0 ≤ (t+1)^2/2 - Real.sqrt 2 * (t+2)/3 := by
    have hh := mul_le_mul_of_nonneg_right h1 (by linarith only [ht] : 0 ≤ t+2)
    linarith only [hh, ht, sq_nonneg (t-1)]
  unfold normalized
  linarith only [h2, mul_nonneg (sq_nonneg (t-1)) hc]

theorem normalized_strict {y t : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (ht : 1 ≤ t) (ht' : t ≤ Real.sqrt 2) :
    (6+y)/(3+y)^2 < normalized y t := by
  have h0 := normalized_zero ht ht'
  have h1 := normalized_one ht
  have hchord : (6+y)/(3+y)^2 ≤ 2/3 - 11*y/48 := by
    rw [div_le_iff₀ (by positivity)]
    have hp := mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hy'))
      (by positivity : 0 ≤ 45+11*y)
    linarith only [hp]
  apply hchord.trans_lt
  have hh := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy')
  have hi := mul_lt_mul_of_pos_left h1 hy
  unfold normalized at hh hi ⊢
  linarith only [hh, hi]

theorem normalize_cost {u v y t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : y^2 = u+v) (ht : y*t = Real.sqrt u + Real.sqrt v) :
    localCost u v = y^3 * normalized y t := by
  have hu' := Real.sq_sqrt hu
  have hv' := Real.sq_sqrt hv
  have ha : 2 * (u * Real.sqrt u + v * Real.sqrt v) =
      3*y^2*(y*t) - (y*t)^3 := by
    rw [ht, hy]
    generalize Real.sqrt u = a at *
    generalize Real.sqrt v = b at *
    rw [← hu', ← hv']
    ring
  have hb : (u-v)^2 = (y*t)^2 * (2*y^2 - (y*t)^2) := by
    rw [ht, hy]
    generalize Real.sqrt u = a at *
    generalize Real.sqrt v = b at *
    rw [← hu', ← hv']
    ring
  unfold localCost normalized
  rw [hb, show u * Real.sqrt u + v * Real.sqrt v =
    (3*y^2*(y*t) - (y*t)^3)/2 by linarith only [ha]]
  ring

theorem bend_strict {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < u+v) (hs' : u+v ≤ 1) : bend (u+v) < localCost u v := by
  let y := Real.sqrt (u+v)
  let t := (Real.sqrt u + Real.sqrt v) / y
  have hy : 0 < y := Real.sqrt_pos.mpr hs
  have hy2 : y^2 = u+v := Real.sq_sqrt hs.le
  have hy' : y ≤ 1 := by nlinarith only [hy2, hs', hy]
  have hu' := Real.sq_sqrt hu
  have hv' := Real.sq_sqrt hv
  have ht : 1 ≤ t := by
    apply (le_div_iff₀ hy).mpr
    nlinarith only [hy2, hu', hv', hy, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have ht' : t ≤ Real.sqrt 2 := by
    apply (div_le_iff₀ hy).mpr
    have h2 : (Real.sqrt 2 * y)^2 = 2 * (u+v) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hy2]
    nlinarith only [h2, hu', hv', sq_nonneg (Real.sqrt u - Real.sqrt v),
      show 0 ≤ Real.sqrt 2 * y by positivity, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  have he : y*t = Real.sqrt u + Real.sqrt v := mul_div_cancel₀ _ hy.ne'
  have hb : bend (u+v) = y^3 * ((6+y)/(3+y)^2) := by
    change u+v - 9*(u+v)/(3+y)^2 = _
    rw [← hy2]
    field_simp
    ring
  rw [hb, normalize_cost hu hv hy2 he]
  exact mul_lt_mul_of_pos_left (normalized_strict hy hy' ht ht') (by positivity)

theorem bend_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs' : u+v ≤ 1) : bend (u+v) ≤ localCost u v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have hu' : u = 0 := by linarith only [hu, hv, h]
    have hv' : v = 0 := by linarith only [hu, hv, h]
    simp [hu', hv', bend, localCost]
  exact (bend_strict hu hv h hs').le

theorem bend_support {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    bend a + slope a * (s-a) ≤ bend s := by
  let y := Real.sqrt s
  let z := Real.sqrt a
  have hy : 0 ≤ y := Real.sqrt_nonneg s
  have hz : 0 ≤ z := Real.sqrt_nonneg a
  have hy' : y^2 = s := Real.sq_sqrt hs
  have hz' : z^2 = a := Real.sq_sqrt ha
  change a - 9*a/(3+z)^2 + (1-27/(3+z)^3)*(s-a) ≤ s - 9*s/(3+y)^2
  rw [← hy', ← hz']
  field_simp
  linarith only [mul_nonneg (sq_nonneg (y-z))
    (show 0 ≤ y^2 + (6+2*z)*y + 3*z by positivity)]

end LinearRate
