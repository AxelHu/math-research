import SliceOscillations.Spectrum.ShellEnergy

/-! Entire shrinking annuli violate every square of a summable
dyadic envelope. The bad phase need not be chosen in advance. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Annuli

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real PerfectSupport Dyadic ShellEnergy

theorem frequent {U : Set Torus} (h : ¬ Summable (amplitudes U))
    {b : ℕ → ℝ} (s : Summable b) :
    ∃ᶠ r in atTop, ∀ x ∈ window r, b r ^ 2 < 2 * 2^r * Loss.drop U x := by
  intro opp
  let good := fun r => ∀ x ∈ window r, b r ^ 2 < 2 * 2^r * Loss.drop U x
  have bad : ∀ᶠ r in atTop, ¬ good r := opp
  have select (r : ℕ) : ∃ t ∈ window r,
      ¬ good r → 2 * 2^r * Loss.drop U t ≤ b r ^ 2 := by
    by_cases v : good r
    · exact ⟨arc r,in_window r,fun hv => False.elim (hv v)⟩
    have a := v
    unfold good at a
    push Not at a
    obtain ⟨x,p,c⟩ := a
    exact ⟨x,p,fun _ => c⟩
  choose τ w u using select
  apply ShellEnergy.divergent h w
  apply Summable.of_norm_bounded_eventually_nat s.norm
  filter_upwards [bad] with r v
  rw [score,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs,Real.sqrt_le_iff,sq_abs]
  exact ⟨abs_nonneg _,u r v⟩

theorem shrink : Tendsto (fun r : ℕ => (3*π/4) / 2^r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem inside {V : Set Torus} (v : V ∈ 𝓝 (0:Torus)) :
    ∀ᶠ r in atTop, window r ⊆ V := by
  obtain ⟨δ,p,b⟩ := Metric.mem_nhds_iff.mp v
  filter_upwards [shrink.eventually (gt_mem_nhds p)] with r a x m
  exact b (mem_ball_zero_iff.mpr (lt_of_le_of_lt m.2 a))

end SliceOscillations.Spectrum.Annuli
