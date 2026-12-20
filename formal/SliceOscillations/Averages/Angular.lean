import SliceOscillations.Averages.Tent

/-! The ordinary angular mean converges to the Riesz kernel divided by π.
The estimate is uniform in the regularization width and works off the diagonal. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Angular

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Tent intervalIntegral

def raw (d r : ℝ) := ∫ x in -(π/2)..π/2, wave d r x

def mean (d r : ℝ) := raw d r / π

theorem ends : -(π/2) ≤ π/2 := by linarith [pi_pos]

theorem raw_nonneg (d r : ℝ) : 0 ≤ raw d r :=
  integral_nonneg_of_forall ends (fun _ => Tent.nonneg _ _)

theorem slope {x : ℝ} (hx : x ∈ Icc (-(π/2)) (π/2)) : 1 - cos x ≤ |sin x| := by
  have a : 0 ≤ cos x * |sin x| := mul_nonneg (cos_nonneg_of_mem_Icc hx) (abs_nonneg _)
  have b := abs_nonneg (sin x)
  nlinarith [sq_abs (sin x),sin_sq_add_cos_sq x,cos_nonneg_of_mem_Icc hx]

theorem lower {d r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-(π/2)) (π/2)) :
    (1 - d/r) * wave d r x ≤ wave d r x * cos x := by
  by_cases h : d ≤ |r * sin x|
  · rw [wave,tent,max_eq_left (sub_nonpos.mpr h),zero_div,zero_mul,mul_zero]
  rw [abs_mul,abs_of_pos hr,mul_comm] at h
  have s := (slope hx).trans ((le_div_iff₀ hr).mpr (le_of_not_ge h))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Tent.nonneg d _)

theorem squeeze {d r : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    (1 - d/r) * raw d r ≤ r⁻¹ ∧ r⁻¹ ≤ raw d r := by
  have c := wave_cont d r
  have i : IntervalIntegrable (fun x => wave d r x * cos x) volume (-(π/2)) (π/2) := (c.mul continuous_cos).intervalIntegrable (-(π/2)) (π/2)
  rw [← weighted hd hr,raw,← intervalIntegral.integral_const_mul]
  refine ⟨integral_mono_on ends ((continuous_const.mul c).intervalIntegrable _ _) i
    (fun _ hx => lower (hd.trans_le hr) hx),?_⟩
  exact integral_mono_on ends i (c.intervalIntegrable _ _)
    (fun x _ => mul_le_of_le_one_right (Tent.nonneg _ _) (cos_le_one x))

theorem error {d r : ℝ} (hd : 0 < d) (hr : d ≤ r/2) :
    raw d r ≤ 2 * r⁻¹ ∧ |raw d r - r⁻¹| ≤ (d/r) * (2 * r⁻¹) := by
  have p : 0 < r := by linarith
  obtain ⟨a,b⟩ := squeeze hd (show d ≤ r by linarith)
  have c : d/r ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith)
  have m : raw d r ≤ 2 * r⁻¹ := by nlinarith [raw_nonneg d r]
  refine ⟨m,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr b)]
  exact le_trans (show raw d r - r⁻¹ ≤ (d/r) * raw d r by linarith)
    (mul_le_mul_of_nonneg_left m (by positivity))

theorem bound {d r : ℝ} (hd : 0 < d) (hr : 0 < r) : |mean d r| ≤ 2 * r⁻¹ := by
  rw [mean,abs_of_nonneg (div_nonneg (raw_nonneg d r) pi_pos.le)]
  by_cases a : d ≤ r/2
  · exact (div_le_self (raw_nonneg _ _) (by linarith [two_le_pi] : 1 ≤ π)).trans
      (error hd a).1
  have b : raw d r ≤ π * d⁻¹ := by
    have u := integral_mono_on (μ := volume) ends ((wave_cont d r).intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_const (c := d⁻¹)) (fun x _ => upper hd (r * sin x))
    rw [intervalIntegral.integral_const,smul_eq_mul,show π/2 - -(π/2) = π by ring] at u
    exact u
  refine (div_le_iff₀ pi_pos).mpr (b.trans ?_)
  rw [mul_comm (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
  have h := one_div_le_one_div_of_le (by positivity : 0 < r/2) (le_of_not_ge a)
  rw [one_div,one_div,inv_div,div_eq_mul_inv] at h
  exact h

theorem limit {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (z : Tendsto d atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : Tendsto (fun n => mean (d n) r) atTop (𝓝 (r⁻¹ / π)) := by
  have small : Tendsto (fun n => d n/r * (2 * r⁻¹)) atTop (𝓝 0) := by
    simpa using (z.div_const r).mul_const (2 * r⁻¹)
  have a : Tendsto (fun n => raw (d n) r) atTop (𝓝 (r⁻¹)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [z.eventually (gt_mem_nhds (show 0 < r/2 by positivity)),
      small.eventually (gt_mem_nhds hε)] with n hn he
    rw [Real.dist_eq]
    exact (error (hd n) (le_of_lt hn)).2.trans_lt he
  exact a.div_const _

end SliceOscillations.Averages.Angular
