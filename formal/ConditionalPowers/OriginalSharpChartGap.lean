import ConditionalPowers.OriginalPlaneChartMetric
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped NNReal
namespace ConditionalPowers.OriginalSharpChartGap
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private theorem proj (P:X→L[ℝ]Y) (x:X):P (P.kerᗮ.starProjection x)=P x:=by
  rw [Submodule.starProjection_orthogonal_val,map_sub]
  have h:P (P.ker.starProjection x)=0:=(P.ker.orthogonalProjection x).property
  rw [h,sub_zero]
/-- Reverse inequality in a fixed chart. The constants only need
uniform bounds on the chart matrices and their fixed right inverse. -/
theorem reverse (P Q:X→L[ℝ]Y) (R:Y→L[ℝ]X) (pr:∀ y,P (R y)=y) (qr:∀ y,Q (R y)=y):
    ‖Q-P‖≤‖Q‖*‖Q.kerᗮ.starProjection-P.kerᗮ.starProjection‖*(1+‖R‖*‖P‖):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity);intro x
  let v:=x-R (P x)
  have zv:v∈P.ker:=by change P (x-R (P x))=0;rw [map_sub,pr,sub_self]
  have pv:P.kerᗮ.starProjection v=0:=by rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr zv,sub_self]
  have eq:(Q-P) x=Q ((Q.kerᗮ.starProjection-P.kerᗮ.starProjection) v):=by
    simp only [ContinuousLinearMap.sub_apply,pv,sub_zero,proj];change Q x-P x=Q (x-R (P x));rw [map_sub,qr]
  have vb:‖v‖≤(1+‖R‖*‖P‖)*‖x‖:=by
    change ‖x-R (P x)‖≤_
    calc
      _≤‖x‖+‖R‖*‖P x‖:=(norm_sub_le ..).trans (add_le_add_right (R.le_opNorm _) _)
      _≤‖x‖+‖R‖*(‖P‖*‖x‖):=by gcongr;exact P.le_opNorm _
      _=_:=by ring
  rw [eq]
  calc
    _≤‖Q‖*(‖Q.kerᗮ.starProjection-P.kerᗮ.starProjection‖*‖v‖):=(Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Q.kerᗮ.starProjection-P.kerᗮ.starProjection).le_opNorm _) (norm_nonneg _))
    _≤‖Q‖*(‖Q.kerᗮ.starProjection-P.kerᗮ.starProjection‖*((1+‖R‖*‖P‖)*‖x‖)):=by gcongr
    _=_:=by ring
#print axioms reverse
end ConditionalPowers.OriginalSharpChartGap
