import ObservedBands.ShiftEnergy.Tail

/-! The sampling measure may be supported on a slab, an annulus,
or any measurable subset of the ball with a bounded cutoff. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω] {μ : Measure Ω}
  {ρ C D M τ : ℝ} {T : V →L[ℝ] Y}

def Band (μ : Measure Ω) (j : Ω → Y) (R : ℝ) :=
  Measurable j ∧ μ.map j ≤ volume.restrict (closedBall (0:Y) R)

theorem sample_energy {j : Ω → Y} (hp : PairConstant.{u} Y C) (hc : 0≤C)
    (hM : 0<M) (hρ : 1≤ρ) (hj : Band μ j (ρ*M^2)) (h : Tail ν T M τ D) :
    FixedEstimate ν μ (fun t => T.adjoint (j t)) (C*ρ^Module.finrank ℝ Y*D*M^(2*τ)) := by
  intro f hf
  let κ := volume.restrict (closedBall (0:Y) (ρ*M^2))
  letI : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hm := T.adjoint.continuous.measurable
  have hi := integrable_sq (μ:=κ) hm hf
  have ha := integral_map hj.1.aemeasurable
    (((hf.continuous.measurable.comp hm).norm.pow_const 2).aestronglyMeasurable (μ:=μ.map j))
  refine le_trans ha.symm.le ?_
  exact (integral_mono_measure hj.2 (Eventually.of_forall fun _ => sq_nonneg _) hi).trans
    (tail_energy hp hc hM hρ h f hf)

end ShiftEnergy
