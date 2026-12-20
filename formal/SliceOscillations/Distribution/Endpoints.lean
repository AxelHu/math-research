import SliceOscillations.Distribution.Statistics

/-! The upper essential endpoint, as well as zero, belongs to the
support. Both endpoints are shared by all typical observations. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Endpoints

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles LengthLaw Statistics

theorem null {s : Set ℝ} (m : MeasurableSet s) :
    prob s = 0 ↔ ∀ᵐ x : Torus, phase x ∉ s := by
  rw [LengthLaw.apply m,mul_eq_zero,or_iff_right
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)),measure_eq_zero_iff_ae_notMem]
  rfl

theorem inside : ∀ᵐ t ∂prob, t ∈ Icc 0 topLength := by
  change prob (Icc 0 topLength)ᶜ = 0
  exact (null measurableSet_Icc.compl).mpr
    (ae_cap.mono fun x h => fun a => a ⟨Statistics.nonneg x,h⟩)

theorem subset : prob.support ⊆ Icc 0 topLength :=
  Measure.support_subset_of_isClosed isClosed_Icc inside

theorem upper : topLength ∈ prob.support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U h => ?_
  obtain ⟨δ,p,b⟩ := Metric.mem_nhds_iff.mp h
  refine lt_of_lt_of_le ?_ (measure_mono b)
  by_contra! ne
  have out := (null measurableSet_ball).mp (le_antisymm ne bot_le)
  suffices topLength ≤ topLength - δ from (sub_lt_self topLength p).not_ge this
  apply cap_le
  filter_upwards [ae_cap,out] with x hi lo
  rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi),not_lt] at lo
  linarith

theorem tails {b : ℝ} (h : topLength < b) : prob (Ici b) = 0 := by
  apply (null measurableSet_Ici).mpr
  filter_upwards [ae_cap] with x hx using (hx.trans_lt h).not_ge

end SliceOscillations.Distribution.Endpoints
