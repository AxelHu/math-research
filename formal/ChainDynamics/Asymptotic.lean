import ChainDynamics.Diamond
import ChainDynamics.Rate
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Exact asymptotics on the symmetric four-point orbit. The reciprocal
increments converge to one, so Cesàro averaging gives n rₙ → 1. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Diamond

open MeasureTheory Filter Topology Finset

theorem bounds (n : ℕ) : 0 < r n ∧ r n ≤ 1 / 2 := by
  induction n with
  | zero => rw [initial]; norm_num
  | succ n ih =>
    rw [recurrence]
    constructor
    · have h : 0 < 1 - r n := by linarith [ih.2]
      linarith [mul_pos ih.1 h]
    · linarith [sq_nonneg (r n), ih.2]

theorem reciprocal_step (n : ℕ) : (r (n + 1))⁻¹ - (r n)⁻¹ = (1 - r n)⁻¹ := by
  have hr := (bounds n).1.ne'
  have hn : 1 - r n ≠ 0 := by linarith [(bounds n).2]
  rw [recurrence, show r n - r n ^ 2 = r n * (1 - r n) by ring]
  field_simp
  ring

theorem reciprocal_bounds (n : ℕ) :
    (n : ℝ) + 2 ≤ (r n)⁻¹ ∧ (r n)⁻¹ ≤ 2 * ((n : ℝ) + 1) := by
  induction n with
  | zero => rw [initial]; norm_num
  | succ n ih =>
    have h : 0 < 1 - r n := by linarith [(bounds n).2]
    have hlo : 1 ≤ (1 - r n)⁻¹ := by
      rw [← one_div, le_div_iff₀ h]
      linarith [(bounds n).1]
    have hhi : (1 - r n)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ h]
      linarith [(bounds n).2]
    rw [Nat.cast_succ]
    constructor <;> linarith only [ih.1, ih.2, reciprocal_step n, hlo, hhi]

theorem lower_bound (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 2 * r n := by
  have h := (reciprocal_bounds n).2
  rw [← one_div, div_le_iff₀ (bounds n).1] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

theorem tendsto_zero : Tendsto r atTop (𝓝 0) := by
  have h : Tendsto (fun n => (r n)⁻¹) atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n : ℝ) ≤ _ by linarith [(reciprocal_bounds n).1]))
      tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp h

theorem asymptotic : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun n : ℕ => (r (n + 1))⁻¹ - (r n)⁻¹) atTop (𝓝 1) := by
    simp_rw [reciprocal_step]
    simpa using (tendsto_zero.const_sub 1).inv₀ (by norm_num)
  have hinit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (r 0)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)).mul_const (r 0)⁻¹
  have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (r n)⁻¹) atTop (𝓝 1) := by
    have h := hdiff.cesaro.add hinit
    simp only [sum_range_sub (fun i => (r i)⁻¹), mul_sub, sub_add_cancel, add_zero] at h
    exact h
  simpa [mul_comm] using hz.inv₀ (by norm_num)

theorem crossing_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * op.crossingProbability start n) atTop (𝓝 2) := by
  have h := (asymptotic.pow 2).const_mul 2
  simp only [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards with n
  rw [crossing]
  ring

theorem remaining_exact (n : ℕ) : op.remaining start n = 2 * r n := by
  let u := fun k => op.remaining start k - 2 * r k
  have hc (k : ℕ) : u k = u 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply Eq.trans _ ih
      unfold u
      rw [op.remaining_step start (D.summable_crossing op start hd) k, crossing k, recurrence]
      ring
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (D.remaining_tendsto op start hd).sub (tendsto_zero.const_mul 2)
  have hcert : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)) := tendsto_const_nhds
  have hu : u 0 = 0 := tendsto_nhds_unique hcert
    (ht.congr' (Eventually.of_forall hc))
  exact sub_eq_zero.mp ((hc n).trans hu)

end AnalyticSpectrum.Uncross.Diamond
