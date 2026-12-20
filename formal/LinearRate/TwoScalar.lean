import LinearRate.TwoAtoms
import LinearRate.Shift

/-! The diagonal estimate controls the loss for each ordered crossing
pair. We keep the full quadratic defect for subsequent stability results. -/

noncomputable section

namespace LinearRate.RankTwo

def stepFactor (p : ℝ) := (1 - Real.sqrt (p / 2)) ^ 2

def defect (r a b : ℝ) := (r - a - b) ^ 2 + (a - b) ^ 2 / 2

theorem defect_nonneg (r a b : ℝ) : 0 ≤ defect r a b := by
  unfold defect
  positivity

theorem defect_zero {r a b : ℝ} (h : defect r a b ≤ 0) : 2 * a = r ∧ 2 * b = r := by
  unfold defect at h
  have h1 : (r - a - b)^2 = 0 := by linarith only [h, sq_nonneg (a-b), sq_nonneg (r-a-b)]
  have h2 : (a - b)^2 = 0 := by linarith only [h, sq_nonneg (a-b), h1]
  have h3 := sq_eq_zero_iff.mp h1
  have h4 := sq_eq_zero_iff.mp h2
  constructor <;> linarith only [h3, h4]

theorem root_small {p : ℝ} (hp : p ≤ 1) : Real.sqrt (p / 2) < 1 := by
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  linarith only [hp]

theorem scalar {r a b p : ℝ} (hr : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ r) (hb' : b ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : p + a ^ 2 + b ^ 2 ≤ r ^ 2) :
    (1 - r + a) * (1 - r + b) ≤ stepFactor p ∧
    (2 - r - Real.sqrt (p/2)) * defect r a b ≤
      2 * (r + Real.sqrt (p/2)) * (stepFactor p - (1 - r + a) * (1 - r + b)) := by
  let u := r - (a + b)/2
  let t := Real.sqrt (p/2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t < 1 := root_small hp'
  have ht2 : t ^ 2 = p/2 := Real.sq_sqrt (by positivity)
  have hu : 0 ≤ u := by unfold u; linarith only [ha', hb']
  have hu' : u ≤ r := by unfold u; linarith only [ha, hb]
  have hgap : 2*t^2 + defect r a b ≤ 2*u^2 := by
    unfold u defect
    linarith only [ht2, hd]
  have htu := compare_square (x := t) hu
    (by linarith only [hgap, defect_nonneg r a b])
  have hpos : 0 < 2-r-t := by linarith only [hr, ht']
  have hlin : 0 < 2-u-t := by linarith only [hu', hpos]
  have he : stepFactor p - (1 - r + a)*(1 - r + b) =
      (u - t)*(2 - u - t) + (a - b)^2/4 := by
    unfold stepFactor t u
    ring
  constructor
  · apply sub_nonneg.mp
    rw [he]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr htu) hlin.le) (by positivity)
  rw [he]
  have hq := mul_le_mul_of_nonneg_left hgap hpos.le
  have hd' := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr htu)
  have hw := mul_nonneg (add_nonneg (ha.trans ha') ht) (sq_nonneg (a-b))
  linarith only [hq, hd', hw]

end LinearRate.RankTwo
