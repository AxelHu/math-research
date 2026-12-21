import ConformalFibres.LogScales

/-! Exact dimension passes to an absolutely continuous finite law. This
supplies the output input to the posterior upper estimate. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  {m ν : Measure Y} [IsLocallyFiniteMeasure m] [IsFiniteMeasure ν] {D : ℝ}

theorem ExactDimension.of_ac (hm : ExactDimension m D) (hac : ν ≪ m) :
    ExactDimension ν D := by
  unfold ExactDimension at hm ⊢
  have hr := ae_density_bounds (ν.measurable_rnDeriv m)
    (ν.withDensity_rnDeriv_eq m hac).symm
  filter_upwards [hm.filter_mono hac.ae_le, hr,
      (Besicovitch.ae_tendsto_rnDeriv ν m).filter_mono hac.ae_le]
    with y hy hd hratio
  have hlim := (ENNReal.tendsto_toReal hd.2).comp hratio
  have hn := ENNReal.toReal_pos hd.1 hd.2
  have he := ((hlim.log hn.ne').div_atBot Real.tendsto_log_nhdsGT_zero).add hy
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hlim.eventually_ne hn.ne'] with r h
  simp only [Function.comp_apply, ENNReal.toReal_div] at h ⊢
  have hne := div_ne_zero_iff.mp h
  rw [Real.log_div hne.1 hne.2, sub_div, sub_add_cancel]

end ConformalFibres
