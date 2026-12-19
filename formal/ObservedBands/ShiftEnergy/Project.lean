import ObservedBands.ShiftEnergy.Cap

/-! A Euclidean estimate for the weighted Fourier energy in a
ball. The constant depends only on the target space, even for
subprobabilities, arbitrary projections and singular source laws. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric PeakFlat.LowPassSchwartz
open PeakFlat.ActualMoment PeakFlat.LowPassProbability
open scoped ENNReal
universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {R U : ℝ} {T : V →L[ℝ] Y}

def PairConstant (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (C : ℝ) : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsFiniteMeasure ν]
    (T : V →L[ℝ] Y) (R : ℝ), 0<R →
    FixedEstimate ν (volume.restrict (closedBall (0:Y) R)) T.adjoint
      (C*R^Module.finrank ℝ Y*(ν.prod ν).real (closePairs T R⁻¹))

theorem pair_constant (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] :
    ∃ C : ℝ, 0<C ∧ PairConstant.{u} Y C := by
  obtain ⟨κ,hκ,hBand,c,hc,hLow⟩ := exists_lowPass_probability (V:=Y) 1 zero_le_one
  letI := hκ
  have hDom := lower_volume_measure_domination κ hc.le hLow
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro V _ _ _ _ _ ν _ T R hR f hf
  let F := fun y => ‖transform ν f (T.adjoint y)‖^2
  have hi : Integrable (fun y => F (R • y)) κ :=
    integrable_sq (L:=fun y => T.adjoint (R • y)) (by fun_prop) hf
  have hb := integral_mono_measure hDom
    (Eventually.of_forall fun y => show 0≤F (R • y) from sq_nonneg _) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul,unit_ball_rescaling F hR] at hb
  have h := hb.trans (lowpass_pair T hR hf hBand)
  change (∫ y in closedBall (0:Y) R, F y)≤_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0≤c⁻¹*R^Module.finrank ℝ Y))
  exact le_of_eq (by field_simp)

theorem projection_energy {C : ℝ} (hp : PairConstant.{u} Y C) (hc : 0≤C)
    (hR : 0<R) (hb : Cap ν T R⁻¹ U) :
    FixedEstimate ν (volume.restrict (closedBall (0:Y) R)) T.adjoint
      (C*R^Module.finrank ℝ Y*(U*ν.real Set.univ)) := by
  intro f hf
  exact (hp V ν T R hR f hf).trans
    (mul_le_mul_of_nonneg_left (pairs_cap hb) (by positivity))

end ShiftEnergy
