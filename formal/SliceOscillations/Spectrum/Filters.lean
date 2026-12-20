import SliceOscillations.Spectrum.Residual
import Mathlib.Analysis.Normed.Group.Tannery

/-! Any countable absolutely summable complex filter preserves
the residual vanishing property, with no positivity restriction. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Filters

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual
variable {ι : Type} {f : Torus → ℂ} {w : ι → ℂ}

def combine (f : Torus → ℂ) (z : ι → Torus) (w : ι → ℂ) (x : Torus) :=
  ∑' i, w i * f (x + z i)

theorem majorant {B : ℝ} (b : ∀ x, ‖f x‖ ≤ B) (z : ι → Torus) (w : ι → ℂ)
    (x : Torus) (i : ι) : ‖w i * f (x+z i)‖ ≤ ‖w i‖ * B := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)

theorem summable (s : Signal f) (z : ι → Torus) (h : Summable (fun i => ‖w i‖))
    (x : Torus) : Summable (fun i => ‖w i * f (x + z i)‖) := by
  obtain ⟨B,_,b⟩ := s.bounded
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (majorant b z w x) (h.mul_right B)

variable [Countable ι]

theorem measurable (s : Signal f) (z : ι → Torus) (h : Summable (fun i => ‖w i‖)) :
    Measurable (combine f z w) := by
  refine measurable_of_tendsto_metrizable' (f := fun t : Finset ι =>
    fun x => ∑ i ∈ t, w i * f (x+z i)) atTop ?_ (tendsto_pi_nhds.mpr ?_)
  · intro t
    exact Finset.measurable_fun_sum _ fun _ _ =>
      measurable_const.mul (s.measurable.comp (measurable_id.add measurable_const))
  intro x
  exact (summable s z h x).of_norm.hasSum

theorem preserves (s : Signal f) (z : ι → Torus) (h : Summable (fun i => ‖w i‖)) :
    Signal (combine f z w) := by
  obtain ⟨B,p,b⟩ := s.bounded
  refine ⟨measurable s z h,⟨∑' i, ‖w i‖*B,tsum_nonneg (fun _ => by positivity),?_⟩,?_⟩
  · intro x
    have a := summable s z h x
    exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_tsum (majorant b z w x) (h.mul_right B))
  have many : ∀ᶠ x in residual Torus, ∀ i,
      Tendsto (fun t => f (t + z i)) (𝓝 x) (𝓝 0) :=
    eventually_countable_forall.mpr fun i => Residual.shift s.residual (z i)
  filter_upwards [many] with x u
  have t := tendsto_tsum_of_dominated_convergence (f := fun t i => w i * f (t+z i))
    (g := fun _ => 0) (𝓕 := 𝓝 x) (h.mul_right B)
    (fun i => by simpa only [mul_zero] using (u i).const_mul (w i))
    (Eventually.of_forall fun t => majorant b z w t)
  rw [tsum_zero] at t
  exact t

theorem representative (z : ι → Torus) (h : Summable (fun i => ‖w i‖))
    {g : Torus → ℂ} (a : combine width z w =ᵐ[haar] g) (c : Continuous g) : g = 0 :=
  Residual.unique (preserves signal z h).residual a c

end SliceOscillations.Spectrum.Filters
