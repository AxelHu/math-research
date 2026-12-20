import SliceOscillations.Spectrum.Multiplier
import SliceOscillations.Spectrum.Coefficients

/-! Cross Parseval and the autocorrelation expansion. The same
expansion supplies a compactly supported frequency window by taking
a short arc as the signal. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Parseval

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open scoped ComplexConjugate
open Residual

variable {f g : Torus → ℂ}

theorem cross (m : MemLp f 2 Residual.haar) (p : MemLp g 2 Residual.haar) :
    HasSum (fun i => conj (fourierCoeff f i) * fourierCoeff g i)
      (∫ t, conj (f t) * g t ∂Residual.haar) := by
  have s := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr (m.toLp f))
    (fourierBasis.repr (p.toLp g))
  rw [fourierBasis.repr.inner_map_map,L2.inner_def] at s
  simp only [RCLike.inner_apply',fourierBasis_repr,
    fourierCoeff_congr_ae m.coeFn_toLp,fourierCoeff_congr_ae p.coeFn_toLp] at s
  have eq : (∫ t, conj ((m.toLp f) t) * (p.toLp g) t ∂Residual.haar) =
      ∫ t, conj (f t) * g t ∂Residual.haar := by
    refine integral_congr_ae ?_
    filter_upwards [m.coeFn_toLp,p.coeFn_toLp] with t a b
    rw [a,b]
  rw [← eq]
  exact s

def corr (f : Torus → ℂ) (z : Torus) :=
  ∫ x, conj (f x) * f (x+z) ∂Residual.haar

def weights (f : Torus → ℂ) (i : ℤ) : ℂ := (‖fourierCoeff f i‖ ^ 2 : ℝ)

theorem norm_weights (i : ℤ) : ‖weights f i‖ = ‖fourierCoeff f i‖ ^ 2 := by
  rw [weights,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem summable (m : MemLp f 2 Residual.haar) :
    Summable (fun i => ‖weights f i‖) := by
  simp only [norm_weights]
  exact (Coefficients.mass m).summable

theorem expansion (m : MemLp f 2 Residual.haar) (z : Torus) :
    HasSum (fun i => weights f i * fourier i z) (corr f z) := by
  have t : MemLp (fun x => f (x+z)) 2 Residual.haar :=
    m.comp_measurePreserving (measurePreserving_add_right Residual.haar z)
  have s := cross m t
  have eq (i : ℤ) : conj (fourierCoeff f i) * fourierCoeff (fun x => f (x+z)) i =
      weights f i * fourier i z := by
    rw [Multiplier.translate,weights,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  simp_rw [eq] at s
  exact s

end SliceOscillations.Spectrum.Parseval
