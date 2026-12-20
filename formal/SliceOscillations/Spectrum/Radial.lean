import SliceOscillations.Spectrum.Dyadic
import Mathlib.MeasureTheory.Group.AddCircle

/-! The unsigned phase of a positive lag is uniformly distributed on
[0,π]. In particular the lag density of every closed radial interval is explicit. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Radial

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Distribution

def prob : Measure ℝ :=
  ((volume : Measure Torus) univ)⁻¹ • (volume.map (fun x : Torus => ‖x‖))

theorem formula {s : Set ℝ} (m : MeasurableSet s) :
    prob s = ((volume : Measure Torus) univ)⁻¹ * volume {x : Torus | ‖x‖ ∈ s} := by
  rw [prob,Measure.smul_apply,Measure.map_apply continuous_norm.measurable m,smul_eq_mul]
  rfl

instance probability : IsProbabilityMeasure prob := by
  constructor
  rw [formula MeasurableSet.univ]
  exact ENNReal.inv_mul_cancel (measure_univ_ne_zero.mpr (NeZero.ne _)) (measure_ne_top _ _)

def law : ProbabilityMeasure ℝ := ⟨prob,inferInstance⟩

def radial (n : ℕ) := ‖n • Rotation.shift‖

theorem weak : Tendsto (Frequencies.series radial) atTop (𝓝 law) := by
  refine Frequencies.weak fun φ c => ?_
  change Tendsto _ _ (𝓝 (∫ x, φ x ∂prob))
  rw [prob,integral_smul_measure,integral_map continuous_norm.measurable.aemeasurable
    c.measurable.aestronglyMeasurable,ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div]
  simpa only [zero_add,radial,comp_apply] using (LagLaw.sample (c.comp continuous_norm) 0)

theorem closed {a : ℝ} (p : 0 ≤ a) (h : a ≤ π) :
    volume.real (closedBall (0:Torus) a) = 2*a := by
  rw [measureReal_def,AddCircle.volume_closedBall,min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by positivity)]

theorem interval {a b : ℝ} (p : 0 ≤ a) (h : a ≤ b) (q : b ≤ π) :
    prob.real (Icc a b) = (b-a)/π := by
  have e : {x : Torus | ‖x‖ ∈ Icc a b} = closedBall 0 b \ ball 0 a := by
    ext x
    rw [Set.mem_diff,mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt,and_comm]
    rfl
  have b' : ball (0:Torus) a ⊆ closedBall 0 b :=
    fun x u => mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp u).le.trans h)
  have t : volume.real (closedBall (0:Torus) b \ ball 0 a) = 2*b - 2*a := by
    rw [measureReal_diff b' measurableSet_ball,closed (p.trans h) q]
    rw [measureReal_def,← measure_congr AddCircle.closedBall_ae_eq_ball]
    exact congrArg (2*b - ·) (closed p (h.trans q))
  rw [measureReal_def,formula measurableSet_Icc,e,ENNReal.toReal_mul,ENNReal.toReal_inv,
    AddCircle.measure_univ,ENNReal.toReal_ofReal Real.two_pi_pos.le]
  change (2 * π)⁻¹ * volume.real (closedBall (0:Torus) b \ ball 0 a) = _
  rw [t]
  ring

theorem atom {a : ℝ} (p : 0 ≤ a) (q : a ≤ π) : prob {a} = 0 := by
  have h := interval p le_rfl q
  rw [Icc_self,sub_self,zero_div,measureReal_def,ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top _ _)

theorem frequency {a b : ℝ} (p : 0 ≤ a) (h : a ≤ b) (q : b ≤ π) :
    Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter
      fun k => radial k ∈ Icc a b).card : ℝ) / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 ((b-a)/π)) := by
  have z : prob (frontier (Icc a b)) = 0 := by
    rw [frontier_Icc h]
    exact measure_union_null (atom p (h.trans q)) (atom (p.trans h) q)
  rw [← interval p h q]
  exact Frequencies.sets (a := radial) (μ := law) (U := Icc a b) weak z

end SliceOscillations.Spectrum.Radial
