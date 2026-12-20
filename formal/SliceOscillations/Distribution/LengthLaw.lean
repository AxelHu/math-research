import SliceOscillations.Distribution.Angles
import SliceOscillations.CommonLaw

/-! The limiting law is the actual probability distribution of angular
projection length. It sees every neighbourhood of zero without charging
zero itself. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.LengthLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles

theorem toTorus {P : Circle → Prop} (h : ∀ᵐ θ : ℝ, P (Circle.exp θ)) :
    ∀ᵐ x : Torus, P (e x) := by
  let p := AddCircle.equivIoc (2*Real.pi) 0
  have mp : MeasurePreserving (fun x : Torus => (p x).val)
      volume (volume.restrict (Ioc 0 (0+2*Real.pi))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (2*Real.pi))
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_restrict_of_ae h)] with x hx
  have eq : ((p x).val : Torus) = x := p.symm_apply_apply x
  change P (Circle.exp (p x).val) at hx
  rwa [← Transfer.Reflection.coe,eq] at hx

theorem pos : ∀ᵐ x : Torus, 0 < phase x := by
  refine toTorus (P := fun v => 0 < len v) ?_
  filter_upwards [GPLocalSlices.almost_everywhere] with θ h
  exact ENNReal.toReal_pos h.2.2.1.ne'
    (ne_top_of_le_ne_top (by norm_num) (N_length _))

theorem short {b : ℝ} (h : 0 < b) : 0 < volume {x : Torus | phase x < b} := by
  let A := {v : Circle | volume (N v) < ENNReal.ofReal b}
  have op : IsOpen (e ⁻¹' A) :=
    (GPExceptionalTopology.thin_open _).preimage e.continuous
  obtain ⟨w,hw⟩ := GPSharpness.residual.1.nonempty
  have mem : e.symm w ∈ e ⁻¹' A := by
    rw [mem_preimage,e.apply_symm_apply]
    exact (GPSharpness.zero hw).trans_lt (ENNReal.ofReal_pos.mpr h)
  refine (op.measure_pos volume ⟨_,mem⟩).trans_le (measure_mono ?_)
  intro x hx
  change volume (N (e x)) < ENNReal.ofReal b at hx
  have u := (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.ofReal_ne_top).mpr hx
  rw [ENNReal.toReal_ofReal h.le] at u
  exact u

def prob : Measure ℝ :=
  ((volume : Measure Torus) univ)⁻¹ • (volume.map phase)

theorem apply {s : Set ℝ} (m : MeasurableSet s) :
    prob s = ((volume : Measure Torus) univ)⁻¹ * volume (phase ⁻¹' s) := by
  rw [prob,Measure.smul_apply,Measure.map_apply phase_meas m,smul_eq_mul]

instance probability : IsProbabilityMeasure prob := by
  constructor
  rw [apply MeasurableSet.univ,preimage_univ]
  exact ENNReal.inv_mul_cancel (measure_univ_ne_zero.mpr (NeZero.ne _)) (measure_ne_top _ _)

theorem integral {φ : ℝ → ℝ} (c : Continuous φ) :
    ∫ t, φ t ∂prob = value φ := by
  rw [prob,integral_smul_measure,
    integral_map phase_meas.aemeasurable c.measurable.aestronglyMeasurable,
    ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem no_atom : prob {0} = 0 := by
  rw [apply (measurableSet_singleton _)]
  refine mul_eq_zero_of_right _ (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [pos] with x hx using hx.ne'

theorem support : 0 ∈ prob.support := by
  refine (Measure.mem_support_iff_forall 0).mpr fun U h => ?_
  obtain ⟨b,p,u⟩ := Metric.mem_nhds_iff.mp h
  refine lt_of_lt_of_le ?_ (measure_mono u)
  rw [apply measurableSet_ball]
  refine pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ne_of_gt ((short p).trans_le (measure_mono ?_))))
  intro x hx
  rw [mem_preimage,mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ phase x from (Angles.bound _).1)]
  exact hx

end SliceOscillations.Distribution.LengthLaw
