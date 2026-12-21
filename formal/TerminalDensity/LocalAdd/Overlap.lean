import TerminalDensity.LocalAdd.Base
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! The cross-correlation of two bands attains its average over a symmetric interval. -/

open MeasureTheory Set
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q : ℝ → ℝ}

private theorem band_memLp_two (hp : Band P) : MemLp P 2 volume := by
  apply (memLp_two_iff_integrable_sq hp.meas.aestronglyMeasurable).mpr
  refine hp.int.mono' (hp.meas.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (hp.nn x) (hp.top x)

/-- The overlap is a real inner product of a fixed band with an L² translate. -/
theorem continuous_cross (hp : Band P) (hq : Band Q) : Continuous (cross P Q) := by
  have hP := band_memLp_two hp
  have hQ := band_memLp_two hq
  let g : C(ℝ, C(ℝ, ℝ)) :=
    ContinuousMap.curry ⟨fun z : ℝ × ℝ => z.2 + -z.1, continuous_snd.add continuous_fst.neg⟩
  have hm : ∀ t, MeasurePreserving (g t) volume volume :=
    fun t => measurePreserving_add_right volume (-t)
  have cp : Continuous (fun _ : ℝ => hP.toLp P) := continuous_const
  have cq : Continuous (fun _ : ℝ => hQ.toLp Q) := continuous_const
  have ct := cq.compMeasurePreservingLp g.continuous hm (by simp)
  refine (cp.inner (𝕜 := ℝ) ct).congr fun t => ?_
  rw [L2.inner_def, cross]
  apply integral_congr_ae
  filter_upwards [hP.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hQ.toLp Q) (hm t),
    (hm t).quasiMeasurePreserving.ae_eq_comp hQ.coeFn_toLp] with x hx hy hz
  rw [hx, hy, hz, sub_eq_add_neg]
  exact mul_comm (Q (x + -t)) (P x)

/-- Integrate first in the shift and reflect the interval about the input point. -/
theorem integral_cross (hp : Band P) (hq : Band Q) (h : ℝ) :
    (∫ t in -h..h, cross P Q t) = ∫ x, P x * (∫ y in x-h..x+h, Q y) := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc (-h) h)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
  have hi : Integrable (Function.uncurry (fun t x : ℝ => P x * Q (x - t)))
      ((volume.restrict (uIoc (-h) h)).prod volume) := by
    refine (hp.int.comp_snd (volume.restrict (uIoc (-h) h))).mono'
      ((hp.meas.comp measurable_snd).mul
        (hq.meas.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖P z.2 * Q (z.2 - z.1)‖ ≤ P z.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.nn _)]
    exact mul_le_of_le_one_right (hp.nn _) (hq.bound _)
  unfold cross
  rw [intervalIntegral_integral_swap (f := fun t x : ℝ => P x * Q (x - t)) hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change (∫ t in -h..h, P x * Q (x - t)) = P x * (∫ y in x-h..x+h, Q y)
  rw [intervalIntegral.integral_const_mul (P x) (fun t => Q (x - t)),
    intervalIntegral.integral_comp_sub_left Q x, sub_neg_eq_add]

/-- Some shift in the prescribed interval realizes the mean overlap. -/
theorem avg_shift (hp : Band P) (hq : Band Q) {h : ℝ} (hh : 0 < h) :
    ∃ t ∈ Icc (-h) h, (2*h)*cross P Q t = ∫ x, P x * (∫ y in x-h..x+h, Q y) := by
  obtain ⟨t, ht, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (μ := volume) (a := -h) (b := h) (continuous_cross hp hq).continuousOn
    (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => zero_le_one)
  rw [uIcc_of_le (neg_le_self hh.le)] at ht
  refine ⟨t, ht, ?_⟩
  rw [← integral_cross hp hq h, mul_comm]
  simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add,
    ← two_mul] using he.symm

end TerminalDensity.LocalAdd
