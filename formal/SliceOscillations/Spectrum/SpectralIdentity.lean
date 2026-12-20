import SliceOscillations.Spectrum.PerfectSupport
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Integrating each character against the centered spectral measure
recovers the observed lag covariance. Negative lags obey the same formula. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.SpectralIdentity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Atoms

theorem item (j k : ℤ) :
    (∫ t, fourier k t ∂atom j) = (Centered.mass j : ℂ) * fourier j (k • Rotation.shift) := by
  rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (show 0 ≤ Centered.mass j from sq_nonneg _),
    freq,Multiplier.swap]
  exact Complex.real_smul

theorem all (k : ℤ) :
    (∫ t, fourier k t ∂spectrum) = (Correlation.cov (k • Rotation.shift) : ℂ) := by
  letI : IsFiniteMeasure (Measure.sum atom) := Atoms.finite
  have a : Integrable (fourier k : Torus → ℂ) (Measure.sum atom) :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b := hasSum_integral_measure a
  simp_rw [item] at b
  exact b.unique (Centered.expansion _)

theorem lag (k : ℕ) :
    (∫ t, fourier k t ∂spectrum) = (Syndetic.lag k : ℂ) := by
  rw [all,natCast_zsmul]
  rfl

end SliceOscillations.Spectrum.SpectralIdentity
