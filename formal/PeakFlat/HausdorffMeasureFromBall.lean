import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

/-! A positive-measure portion of a set with a uniform local ball
bound already forces the corresponding Hausdorff dimension. -/
noncomputable section
namespace PeakFlat.HausdorffMeasureFromBall
open MeasureTheory Measure Metric Set
open scoped ENNReal NNReal MeasureTheory

theorem local_ball_bound_implies_dimH {V : Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) (S E : Set V) (hE : MeasurableSet E) (hS : 0<ν (S∩E))
    (s : ℝ≥0) {C ε : ℝ≥0∞} (hC : 0<C) (hC₁ : C≠⊤) (hε : 0<ε)
    (hBall : ∀ x∈E,∀ r≤ε,ν (Metric.closedEBall x r)≤C*r^(s:ℝ)) :
    (s:ℝ≥0∞)≤dimH S := by
  let μ := C⁻¹ • ν.restrict E
  have hμ : μ≤μH[(s:ℝ)] := by
    refine Measure.le_hausdorffMeasure _ μ ε hε (fun T hT=>?_ )
    rw [show μ T=C⁻¹*ν (T∩E) by simp only [μ,smul_apply,smul_eq_mul,restrict_apply' hE]]
    by_cases hNon : (T∩E).Nonempty
    · obtain ⟨x,hx,hxE⟩ := hNon
      have hSub : T∩E⊆Metric.closedEBall x (ediam T) :=
        fun y hy=>Metric.edist_le_ediam_of_mem hy.1 hx
      calc
        _ ≤ C⁻¹*ν (Metric.closedEBall x (ediam T)) :=
          mul_le_mul_right (measure_mono hSub) _
        _ ≤ C⁻¹*(C*(ediam T)^((s:ℝ))) :=
          mul_le_mul_right (hBall x hxE _ hT) _
        _ = _ := by rw [←mul_assoc,ENNReal.inv_mul_cancel hC.ne' hC₁,one_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hNon,measure_empty,mul_zero]
      exact zero_le _
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact ne_of_gt ((ENNReal.mul_pos (ENNReal.inv_pos.mpr hC₁).ne' hS.ne').trans_le
    (by simpa only [μ,smul_apply,smul_eq_mul,restrict_apply' hE] using hμ S))

#print axioms local_ball_bound_implies_dimH
end PeakFlat.HausdorffMeasureFromBall
