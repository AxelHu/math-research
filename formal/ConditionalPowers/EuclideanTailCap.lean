import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Real
open scoped ENNReal
namespace ConditionalPowers.EuclideanTailCap
variable {Z:Type*} [MeasurableSpace Z] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z]
abbrev E (k:ℕ):=EuclideanSpace ℝ (Fin k)
abbrev supMap (k:ℕ) : E k→L[ℝ](Fin k→ℝ) := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap

theorem norm_le {k:ℕ} (z:E k) : ‖supMap k z‖≤‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le z i

theorem physical {k:ℕ} (τ:Measure Z) [IsFiniteMeasure τ] (P:Z→L[ℝ]E k)
    (y:E k) (r a c:ℝ) (hc:0≤c)
    (h:(τ.map ((supMap k).comp P)).real (closedBall (supMap k y) r)≤c*a) :
    τ.map P (closedBall y r)≤ENNReal.ofReal c*ENNReal.ofReal a := by
  have hsub : P ⁻¹' closedBall y r⊆((supMap k).comp P) ⁻¹' closedBall (supMap k y) r := by
    intro x hx
    change dist (supMap k (P x)) (supMap k y)≤r
    rw [dist_eq_norm,←map_sub]
    exact (norm_le _).trans (by simpa only [mem_preimage,Metric.mem_closedBall,dist_eq_norm] using hx)
  have hle : (τ.map P).real (closedBall y r)≤c*a := by
    apply le_trans _ h
    simp only [measureReal_def,Measure.map_apply P.continuous.measurable isClosed_closedBall.measurableSet,
      Measure.map_apply ((supMap k).comp P).continuous.measurable isClosed_closedBall.measurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have he:= ENNReal.ofReal_le_ofReal hle
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_mul hc] using he

theorem deletion {X:Type*} [MeasurableSpace X] (τ:Measure X) [IsFiniteMeasure τ] {c a:ℝ} (hc:0≤c)
    (hh:1-τ.real univ≤c*a) : 1-τ univ≤ENNReal.ofReal c*ENNReal.ofReal a := by
  rw [tsub_le_iff_right]
  have h : 1≤c*a+τ.real univ := by linarith
  have he := ENNReal.ofReal_le_ofReal h
  have hle : ENNReal.ofReal (c*a+τ.real univ)≤ENNReal.ofReal c*ENNReal.ofReal a+τ univ := by
    exact (ENNReal.ofReal_add_le ..).trans_eq (by rw [ENNReal.ofReal_mul hc,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)])
  exact (by simpa only [ENNReal.ofReal_one] using he : (1:ℝ≥0∞)≤ENNReal.ofReal (c*a+τ.real univ)).trans hle
#print axioms physical
#print axioms deletion
end ConditionalPowers.EuclideanTailCap
