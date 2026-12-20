import SliceOscillations.Weyl.Uniform

/-! Invariant integrals force finite windows above and below each strict
cut, arbitrarily far along the observed record. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Attain

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Windows

variable {p : Space} {F : Space → ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]
variable {n : ℕ} {z : ℝ}

omit [IsProbabilityMeasure μ] in
theorem approximates {q : Space} (m : q ∈ hull p.1 p.2) (h : Continuous F) (n : ℕ) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun i => Windows.mean p F (s i) n) atTop (𝓝 (Windows.obs n F q)) := by
  obtain ⟨s,t,u⟩ := Limits.extract m
  refine ⟨s,t,?_⟩
  simp only [Windows.formula]
  exact ((continuous_obs h n).tendsto q).comp u

theorem above (k : IsCompact (orbit p)) (m : On (hull p.1 p.2) μ) (h : Continuous F)
    (a : z < ∫ q, F q ∂μ) (t : 0 < n) (L : ℕ) :
    ∃ s ≥ L, z < Windows.mean p F s n := by
  by_contra! d
  apply a.not_ge
  rw [← Uniform.read k m h t]
  have e : ∀ᵐ q ∂μ, Windows.obs n F q ≤ z := by
    filter_upwards [m.2] with q b
    obtain ⟨s,w,c⟩ := approximates b h n
    exact le_of_tendsto c ((w.eventually (eventually_ge_atTop L)).mono fun i v => d (s i) v)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae (Uniform.integrable k m (continuous_obs h n)) (integrable_const z) e

theorem below (k : IsCompact (orbit p)) (m : On (hull p.1 p.2) μ) (h : Continuous F)
    (a : (∫ q, F q ∂μ) < z) (t : 0 < n) (L : ℕ) :
    ∃ s ≥ L, Windows.mean p F s n < z := by
  by_contra! d
  apply a.not_ge
  rw [← Uniform.read k m h t]
  have e : ∀ᵐ q ∂μ, z ≤ Windows.obs n F q := by
    filter_upwards [m.2] with q b
    obtain ⟨s,w,c⟩ := approximates b h n
    exact ge_of_tendsto c ((w.eventually (eventually_ge_atTop L)).mono fun i v => d (s i) v)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae (integrable_const z) (Uniform.integrable k m (continuous_obs h n)) e

end SliceOscillations.Weyl.Attain
