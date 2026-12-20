import SliceOscillations.Distribution.LagRange

/-! Sampling the covariance over lags gives a second empirical
law. Its mean is zero and its support is the entire covariance
interval, including both endpoints. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.LagLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Correlation Syndetic Averages.Maximal

theorem sample {g : Torus → ℝ} (c : Continuous g) (z : Torus) :
    Tendsto (avg (fun n : ℕ => g (z + n • Rotation.shift))) atTop
      (𝓝 (ErgodicMean.mean volume g)) := by
  have i : Integrable g volume :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have many := ErgodicMean.integrable Rotation.ergodic i
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨δ,q,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (ε/3) (by positivity)
  have pos : 0 < volume (ball z δ) := isOpen_ball.measure_pos volume ⟨_,mem_ball_self q⟩
  obtain ⟨x,d,t⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne' (ae_restrict_of_ae many)
  have b (n : ℕ) : |g (z+n • Rotation.shift) -
      g ((fun a : Torus => a + Rotation.shift)^[n] x)| ≤ ε/3 := by
    rw [Angles.iterate,← Real.dist_eq]
    apply le_of_lt
    apply u
    rwa [add_comm z,add_comm x,dist_add_left,dist_comm]
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp t (ε/3)
    (by positivity)] with n hn h
  have a := AverageBound.uniform b hn
  rw [← Real.dist_eq] at a
  exact (dist_triangle _ _ _).trans_lt (lt_of_le_of_lt (add_le_add a h.le) (by linarith))

theorem mean : Tendsto (avg lag) atTop (𝓝 0) := by
  have h := sample Correlation.continuous 0
  simpa only [zero_add,lag,ErgodicMean.mean,Balance.average,zero_div] using h

def prob : Measure ℝ :=
  ((volume : Measure Torus) univ)⁻¹ • (volume.map cov)

theorem apply {s : Set ℝ} (m : MeasurableSet s) :
    prob s = ((volume : Measure Torus) univ)⁻¹ * volume (cov ⁻¹' s) := by
  rw [prob,Measure.smul_apply,Measure.map_apply Correlation.continuous.measurable m,smul_eq_mul]

instance probability : IsProbabilityMeasure prob := by
  constructor
  rw [apply MeasurableSet.univ,preimage_univ]
  exact ENNReal.inv_mul_cancel (measure_univ_ne_zero.mpr (NeZero.ne _)) (measure_ne_top _ _)

theorem integral {φ : ℝ → ℝ} (c : Continuous φ) :
    ∫ t, φ t ∂prob = ErgodicMean.mean volume (φ ∘ cov) := by
  rw [prob,integral_smul_measure,
    integral_map Correlation.continuous.measurable.aemeasurable c.measurable.aestronglyMeasurable,
    ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem support : prob.support = range cov := by
  have closed := (isCompact_range Correlation.continuous).isClosed
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed closed ?_) ?_
  · change prob (range cov)ᶜ = 0
    rw [apply closed.measurableSet.compl]
    simp
  rintro _ ⟨z,rfl⟩
  refine (Measure.mem_support_iff_forall _).mpr fun U h => ?_
  obtain ⟨δ,p,b⟩ := Metric.mem_nhds_iff.mp h
  refine lt_of_lt_of_le ?_ (measure_mono b)
  rw [apply measurableSet_ball]
  have op : IsOpen (cov ⁻¹' ball (cov z) δ) := isOpen_ball.preimage Correlation.continuous
  refine pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) ?_)
  exact (op.measure_pos volume ⟨z,mem_ball_self p⟩).ne'

def law : ProbabilityMeasure ℝ := ⟨prob,inferInstance⟩

theorem weak : Tendsto (Frequencies.series lag) atTop (𝓝 law) := by
  refine Frequencies.weak fun φ c => ?_
  change Tendsto _ _ (𝓝 (∫ x, φ x ∂prob))
  rw [integral c]
  simpa only [zero_add,lag,comp_apply] using (sample (c.comp Correlation.continuous) 0)

end SliceOscillations.Distribution.LagLaw
