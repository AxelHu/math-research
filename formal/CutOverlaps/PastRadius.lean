import CutOverlaps.PastTails
import CutOverlaps.AngleAtoms

/-! Exact dimension is used only at a fixed marginal reading.
The radius is deterministic, the coded point is random, and we
do not assume a null boundary for any grid cell. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Phase

variable {K Ω : Type*} [Fintype K] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Space K) (mx : Measurable X)
    (bounded : ∀ x, ‖X x‖ ≤ 2) {D : ℝ}

include mx in
omit [IsProbabilityMeasure μ] in
theorem radius_info (exactDim : Ball.Exact (μ.map X) D) {R : ℝ} (pos : 0 < R) :
    ∀ᵐ x ∂μ, Tendsto
      (fun k : ℕ => bits ((μ.map X).real (Metric.ball (X x) (R*period k))) / k)
      atTop (𝓝 D) := by
  have mp : MeasurePreserving X μ (μ.map X) := ⟨mx,rfl⟩
  have rad : Tendsto (fun k => R*period k) atTop (𝓝[>] 0) := by
    have e := Ball.periods_zero.const_mul R
    rw [mul_zero] at e
    exact tendsto_nhdsWithin_iff.mpr ⟨e,Eventually.of_forall fun _ => mul_pos pos (period_pos _)⟩
  have lg : Tendsto (fun k : ℕ => bits (R*period k)/k) atTop (𝓝 1) := by
    have tiny : Tendsto (fun k : ℕ => bits R/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have a := tiny.add_const 1
    rw [zero_add] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have posk : 0 < (k:ℝ) := by exact_mod_cast hk
    have eq : bits (R * period k) = bits R + k := by
      rw [← show bits (period k) = (k:ℝ) from Angles.bits_tolerance _]
      unfold bits
      rw [Real.log_mul pos.ne' (period_pos _).ne']
      ring
    rw [eq,add_div,div_self posk.ne']
  filter_upwards [mp.quasiMeasurePreserving.ae exactDim] with x hx
  have z := (hx.comp rad).mul lg
  rw [mul_one] at z
  refine z.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp rad).1.eventually_lt_const zero_lt_one] with k h
  have bp : 0 < bits (R*period k) :=
    div_pos (neg_pos.mpr (Real.log_neg (mul_pos pos (period_pos _)) h)) log_two_pos
  simp only [Function.comp_apply,Ball.ratio_logs]
  rw [←mul_div_assoc,div_mul_cancel₀ _ bp.ne']

theorem surprise_lower (exactDim : Ball.Exact (μ.map X) D) {w : ℝ} (hw : w < D) :
    ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, w*k ≤
      bits (μ.real ((reading X k mx bounded).atPoint x)) := by
  have live : ∀ᵐ x ∂μ, ∀ k, 0 < μ.real ((reading X k mx bounded).atPoint x) :=
    ae_all_iff.mpr fun k => Angles.live_ae μ _
  have hp : 0 < extent K + 1 := add_pos_of_nonneg_of_pos (extent_nn _) zero_lt_one
  filter_upwards [live,radius_info μ X mx exactDim hp] with x hx lim
  filter_upwards [lim.eventually_const_lt hw,eventually_gt_atTop 0] with k atK pk
  refine ((lt_div_iff₀ (by exact_mod_cast pk : 0 < (k:ℝ))).mp atK).le.trans
    (bit_order (hx k) ?_)
  rw [measureReal_def,measureReal_def,Measure.map_apply mx Metric.isOpen_ball.measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  have d := mul_le_mul_of_nonneg_left
    ((Natural.grid K).small k (X y) (X x) hy) (period_pos k).le
  rw [←mul_assoc,mul_comm (period _),TestGeometry.cancel_period,one_mul] at d
  change X y ∈ Metric.ball (X x) ((extent K+1)*period k)
  rw [Metric.mem_ball]
  change dist (X y) (X x) ≤ period k * extent K at d
  linarith only [d,period_pos k]

end CutOverlaps.Dictionary.Past
