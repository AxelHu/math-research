import SliceOscillations.Orbit.UniformOrbit

/-! The Dini divergence persists along every orbit, even on returns
to any fixed neighbourhood. The lower bounds hold uniformly over all initial phases. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.LocalOrbit

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Spectrum Distribution Truncation UniformOrbit

theorem continuous_sub {f g : Torus → ℝ} (c : Continuous f) (d : Continuous g) :
    ErgodicMean.mean volume (fun x => f x - g x) =
      ErgodicMean.mean volume f - ErgodicMean.mean volume g := by
  rw [ErgodicMean.mean,ErgodicMean.mean,ErgodicMean.mean,integral_sub
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),sub_div]

theorem minorant {U V : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U))
    (v : V ∈ 𝓝 (0:Torus)) (K : ℝ) :
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ x, g x ≤ V.indicator (value U) x) ∧
      K < ErgodicMean.mean volume g := by
  obtain ⟨δ,p,b⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨m,small⟩ := (Truncation.limit.eventually (gt_mem_nhds p)).exists
  obtain ⟨n,huge⟩ := InfiniteMean.unbounded h (K+ErgodicMean.mean volume (approx U m))
  refine ⟨fun x => approx U n x - approx U m x,
    (Truncation.continuous _ _).sub (Truncation.continuous _ _),?_,?_⟩
  · intro x
    change approx U n x - approx U m x ≤ _
    by_cases mem : x ∈ V
    · rw [indicator_of_mem mem]
      exact le_trans (sub_le_self _ (Truncation.nonneg _ _ _)) (lower U n x)
    have far : δ ≤ ‖x‖ := le_of_not_gt fun hx => mem (b (mem_ball_zero_iff.mpr hx))
    rw [indicator_of_notMem mem,Truncation.exact_outside _ _ (le_trans (le_of_lt small) far)]
    exact sub_nonpos.mpr (lower U n x)
  rw [continuous_sub (Truncation.continuous _ _) (Truncation.continuous _ _)]
  exact lt_sub_iff_add_lt.mpr huge

theorem divergence {U V : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U))
    (v : V ∈ 𝓝 (0:Torus)) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ x, K < block (V.indicator (value U)) x n :=
  UniformOrbit.all (minorant h v) K

theorem full {U : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U)) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ x, K < block (value U) x n := by
  simpa only [indicator_univ] using divergence h (univ_mem : univ ∈ 𝓝 (0:Torus)) K

theorem lags : Tendsto (Averages.Maximal.avg (fun k : ℕ =>
    Real.sqrt ((Correlation.cov 0 - Syndetic.lag k) / ‖k • Rotation.shift‖) /
      ‖k • Rotation.shift‖)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  have h := PerfectSupport.local_divergence PerfectSupport.zero (univ_mem : univ ∈ 𝓝 (0:Torus))
  filter_upwards [full h K] with n b
  simpa only [block,zero_add,Truncation.value,Loss.total,Syndetic.lag] using (b 0).le

end SliceOscillations.Orbit.LocalOrbit
