import ConformalFibres.Upper
import ConformalFibres.ConditionalPower

/-! Actual convergence of the log mass divided by log radius. The
countable approximating exponents give a common set of good centres. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def ExactDimension (μ : Measure X) (s : ℝ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto
    (fun r : ℝ => Real.log (μ (closedBall x r)).toReal / Real.log r)
    (𝓝[>] 0) (𝓝 s)

theorem log_mass_sandwich {a b r : ℝ} {v : ℝ≥0∞}
    (hr : 0 < r) (hr' : r < 1) (hv : v ≠ ∞)
    (hl : ENNReal.ofReal r ^ b ≤ v) (hu : v ≤ ENNReal.ofReal r ^ a) :
    a ≤ Real.log v.toReal / Real.log r ∧ Real.log v.toReal / Real.log r ≤ b := by
  have h₀ := ENNReal.ofReal_pos.mpr hr
  have hlo := ENNReal.toReal_mono hv hl
  have hhi := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_ne_zero h₀.ne' ENNReal.ofReal_ne_top) hu
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le] at hlo hhi
  have hx := Real.rpow_pos_of_pos hr b
  rw [le_div_iff_of_neg (Real.log_neg hr hr'), div_le_iff_of_neg (Real.log_neg hr hr'),
    ← Real.log_rpow hr, ← Real.log_rpow hr]
  exact ⟨Real.log_le_log (hx.trans_le hlo) hhi, Real.log_le_log hx hlo⟩

theorem exact_of_approximants {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℕ → ℝ≥0} {s : ℝ}
    (ha : ∀ n, LocalPower μ (a n)) (hb : ∀ n, LocalMass μ (b n))
    (hap : ∀ ε : ℝ, 0 < ε → ∃ n, s - ε < (a n : ℝ) ∧ (b n : ℝ) < s + ε) :
    ExactDimension μ s := by
  unfold LocalPower at ha
  unfold LocalMass at hb
  unfold ExactDimension
  filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hb] with x hx hx'
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn, hn'⟩ := hap ε hε
  obtain ⟨j, hj⟩ := hx n
  obtain ⟨l, hl⟩ := hx' n
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have small (k : ℕ) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal r < ((k : ℝ≥0∞) + 1)⁻¹ :=
    ht.eventually (gt_mem_nhds (ENNReal.inv_pos.mpr (by finiteness)))
  filter_upwards [small j, small l, self_mem_nhdsWithin,
    (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with r hrj hrl hr₀ hr₁
  have hr : 0 < r := hr₀
  have h1 := hj _ hrj.le
  have h2 := hl _ hrl.le
  rw [closedEBall_ofReal hr.le] at h1 h2
  have hh := log_mass_sandwich hr hr₁ (measure_ne_top μ _) h2 h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hh.1, hh.2]

theorem approximating_exponents {s : ℝ} (hs : 0 < s) :
    ∃ a b : ℕ → ℝ≥0, (∀ n, (a n : ℝ) < s) ∧ (∀ n, s < (b n : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n, s - ε < (a n : ℝ) ∧ (b n : ℝ) < s + ε) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  refine ⟨fun n => ⟨max 0 (s - δ n), le_max_left _ _⟩,
    fun n => ⟨s + δ n, (add_pos hs (hd n)).le⟩,
    fun n => max_lt hs (sub_lt_self _ (hd n)), fun n => lt_add_of_pos_right _ (hd n), ?_⟩
  intro ε hε
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, (sub_lt_sub_left hn s).trans_le (le_max_right _ _), add_lt_add_right hn s⟩

end ConformalFibres
