import SliceOscillations.Spectrum.Residual

/-! An absolutely summable Fourier series yields a continuous
representative even when the original function is only known to
belong to L². Residual vanishing forces all coefficients to vanish. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Coefficients

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual
variable {f : Torus → ℂ}

theorem square (s : Signal f) : MemLp f 2 haar := by
  obtain ⟨B,_,b⟩ := s.bounded
  exact MemLp.of_bound s.measurable.aestronglyMeasurable B (ae_of_all _ b)

theorem series (m : MemLp f 2 haar) :
    HasSum (fun i => fourierCoeff f i • fourierLp 2 i) (m.toLp f) := by
  have a := hasSum_fourier_series_L2 (m.toLp f)
  rwa [fourierCoeff_congr_ae m.coeFn_toLp] at a

theorem representative (m : MemLp f 2 haar)
    (a : Summable (fun i => ‖fourierCoeff f i‖)) :
    ∃ g : C(Torus,ℂ), f =ᵐ[haar] g := by
  let terms := fun i => fourierCoeff f i • (fourier i : C(Torus,ℂ))
  have summable : Summable terms := by
    apply Summable.of_norm
    simp only [terms,norm_smul,fourier_norm,mul_one]
    exact a
  let g := ∑' i, terms i
  let j := ContinuousMap.toLp (E := ℂ) 2 haar ℂ
  have b : HasSum (fun i => fourierCoeff f i • fourierLp 2 i) (j g) := by
    have t := j.hasSum summable.hasSum
    simp only [terms,map_smul] at t
    exact t
  have eq := (series m).unique b
  have e : m.toLp f =ᵐ[haar] g := by
    rw [eq]
    exact ContinuousMap.coeFn_toLp haar g
  exact ⟨g,m.coeFn_toLp.symm.trans e⟩

theorem divergence (s : Signal f) {n : ℤ} (p : fourierCoeff f n ≠ 0) :
    ¬ Summable (fun i => ‖fourierCoeff f i‖) := by
  intro a
  obtain ⟨g,h⟩ := representative (square s) a
  have e := Residual.unique s.residual h g.continuous
  apply p
  rw [fourierCoeff_congr_ae h,e]
  simp only [fourierCoeff,Pi.zero_apply,smul_zero,integral_zero]

theorem mass (m : MemLp f 2 haar) :
    HasSum (fun i => ‖fourierCoeff f i‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂haar) := by
  have a := hasSum_sq_fourierCoeff (m.toLp f)
  rw [fourierCoeff_congr_ae m.coeFn_toLp] at a
  have eq : (∫ t, ‖m.toLp f t‖ ^ 2 ∂haar) = ∫ t, ‖f t‖ ^ 2 ∂haar :=
    integral_congr_ae (m.coeFn_toLp.mono fun _ h => congrArg (fun x => ‖x‖^2) h)
  rwa [eq] at a

end SliceOscillations.Spectrum.Coefficients
