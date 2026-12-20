import SliceOscillations.Distribution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Baire.BaireMeasurable

/-! A dense set of zero-length projections becomes a residual
zero set of continuity points. This property rules out every
nonzero continuous representative. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Residual

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution.Angles

abbrev haar : Measure Torus := AddCircle.haarAddCircle

def Vanishes {E : Type*} [Zero E] [TopologicalSpace E] (f : Torus → E) :=
  ∀ᶠ x in residual Torus, Tendsto f (𝓝 x) (𝓝 0)

theorem shift {E : Type*} [Zero E] [TopologicalSpace E] {f : Torus → E}
    (h : Vanishes f) (z : Torus) : Vanishes (fun x => f (x+z)) := by
  let t := Homeomorph.addRight z
  have a := (tendsto_residual_of_isOpenMap t.continuous t.isOpenMap).eventually h
  filter_upwards [a] with x hx
  exact hx.comp t.continuous.continuousAt

theorem unique {E : Type*} [Zero E] [TopologicalSpace E] [T2Space E]
    {μ : Measure Torus} [μ.IsOpenPosMeasure] {f g : Torus → E}
    (h : Vanishes f) (a : f =ᵐ[μ] g) (c : Continuous g) : g = 0 := by
  have agree : Dense {x | f x = g x} := Measure.dense_of_ae a
  have z : ∀ᶠ x in residual Torus, g x = 0 := by
    filter_upwards [h] with x hx
    exact (tendsto_nhds_unique_of_frequently_eq hx c.continuousAt
      (mem_closure_iff_frequently.mp (agree x))).symm
  have dense : Dense {x | g x = 0} := dense_of_mem_residual z
  funext x
  exact tendsto_nhds_unique_of_frequently_eq c.continuousAt tendsto_const_nhds
    (mem_closure_iff_frequently.mp (dense x))

theorem zero : Vanishes phase := by
  have many : ∀ᶠ x in residual Torus, e x ∈ GPSharpness.dark :=
    (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      (residual_of_dense_Gδ GPSharpness.residual.2 GPSharpness.residual.1)
  filter_upwards [many] with x hx
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  let A := {v : Circle | volume (N v) < ENNReal.ofReal ε}
  have op : IsOpen (e ⁻¹' A) :=
    (GPExceptionalTopology.thin_open _).preimage e.continuous
  have m : x ∈ e ⁻¹' A := (GPSharpness.zero hx).trans_lt (ENNReal.ofReal_pos.mpr p)
  filter_upwards [op.mem_nhds m] with y hy
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Distribution.Statistics.nonneg y)]
  change volume (N (e y)) < ENNReal.ofReal ε at hy
  have u := (ENNReal.toReal_lt_toReal (ne_top_of_lt hy) ENNReal.ofReal_ne_top).mpr hy
  rw [ENNReal.toReal_ofReal p.le] at u
  exact u

def width (x : Torus) : ℂ := phase x

structure Signal (f : Torus → ℂ) : Prop where
  measurable : Measurable f
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B
  residual : Vanishes f

theorem signal : Signal width := by
  refine ⟨Complex.continuous_ofReal.measurable.comp phase_meas,⟨25,by norm_num,?_⟩,?_⟩
  · intro x
    rw [width,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Distribution.Statistics.nonneg x)]
    exact (Distribution.Angles.bound _).2
  filter_upwards [zero] with x hx
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto _).comp hx

end SliceOscillations.Spectrum.Residual
