import ObservedBands.ShiftEnergy.Cutoff

/-! A cap on the pushforward bounds the probability of nearby
projected pairs. This also applies to a subprobability. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
open scoped ENNReal

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {R U : ℝ} {T : V →L[ℝ] Y}

def Cap (ν : Measure V) (T : V →L[ℝ] Y) (R U : ℝ) : Prop :=
  ∀ y : Y, ν.real (T ⁻¹' closedBall y R)≤U

omit [FiniteDimensional ℝ Y] in
theorem pairs_cap (hc : Cap ν T R U) :
    (ν.prod ν).real (closePairs T R) ≤ U*ν.real Set.univ := by
  have hu := (measureReal_nonneg (μ:=ν) (s:=T ⁻¹' closedBall (0:Y) R)).trans (hc 0)
  have hm : MeasurableSet (closePairs T R) :=
    measurableSet_le (show Continuous (fun z : V × V => ‖T z.1-T z.2‖) by fun_prop).measurable measurable_const
  have he : (ν.prod ν) (closePairs T R) ≤ ENNReal.ofReal U * ν Set.univ := by
    rw [Measure.prod_apply hm,←lintegral_const]
    apply lintegral_mono
    intro x
    have hx : Prod.mk x ⁻¹' closePairs T R = T ⁻¹' closedBall (T x) R := by
      ext y
      change ‖T x-T y‖≤R ↔ T y∈closedBall (T x) R
      rw [mem_closedBall,dist_comm,dist_eq_norm]
    change ν (Prod.mk x ⁻¹' closePairs T R) ≤ ENNReal.ofReal U
    rw [hx]
    have h := ENNReal.ofReal_le_ofReal (hc (T x))
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hu] at h
  exact h

end ShiftEnergy
