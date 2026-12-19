import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped NNReal
namespace ConditionalPowers.OriginalPlaneChartMetric
variable {X Y A:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local instance cX:CompleteSpace X:=FiniteDimensional.complete ℝ X
private theorem contract (K:Submodule ℝ X) (x:X):‖K.starProjection x‖≤‖x‖:=
  (K.starProjection.le_opNorm x).trans ((mul_le_mul_of_nonneg_right K.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))
private theorem cross (P Q:X→L[ℝ]Y) (R:Y→L[ℝ]X) (qr:∀ z,Q (R z)=z):
    ‖Q.kerᗮ.starProjection.comp P.ker.starProjection‖≤‖R‖*‖Q-P‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity);intro x
  let v:=P.ker.starProjection x
  have pv:P v=0:=(P.ker.orthogonalProjection x).property
  have sub:v-R (Q v)∈Q.ker:=by change Q (v-R (Q v))=0;rw [map_sub,qr,sub_self]
  have proj:Q.kerᗮ.starProjection (v-R (Q v))=0:=by
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr sub,sub_self]
  rw [map_sub,sub_eq_zero] at proj
  have obs:Q v=(Q-P) v:=by simp [pv]
  change ‖Q.kerᗮ.starProjection v‖≤_
  rw [proj];calc
    _≤‖R‖*‖Q v‖:=(contract _ _).trans (R.le_opNorm _)
    _≤‖R‖*(‖Q-P‖*‖v‖):=mul_le_mul_of_nonneg_left (obs ▸ (Q-P).le_opNorm _) (norm_nonneg _)
    _≤(‖R‖*‖Q-P‖)*‖x‖:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (contract _ _) (by positivity)
/-- Distance in the usual Grassmann gap metric, realized by actual
orthogonal projections, is controlled by chart matrix distance. A
coordinate pivot gives a common right inverse on the full affine chart. -/
theorem gap (P Q:X→L[ℝ]Y) (R:Y→L[ℝ]X) (pr:∀ z,P (R z)=z) (qr:∀ z,Q (R z)=z):
    ‖P.kerᗮ.starProjection-Q.kerᗮ.starProjection‖≤2*‖R‖*‖P-Q‖:=by
  have self (V:Submodule ℝ X):V.starProjection.adjoint=V.starProjection:=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr V.starProjection_isSymmetric
  have adj:‖P.ker.starProjection.comp Q.kerᗮ.starProjection‖=‖Q.kerᗮ.starProjection.comp P.ker.starProjection‖:=by
    calc
      _=‖(Q.kerᗮ.starProjection.comp P.ker.starProjection).adjoint‖:=by rw [ContinuousLinearMap.adjoint_comp,self,self]
      _=_:=ContinuousLinearMap.adjoint.norm_map _
  have dec:P.kerᗮ.starProjection-Q.kerᗮ.starProjection=P.kerᗮ.starProjection.comp Q.ker.starProjection-P.ker.starProjection.comp Q.kerᗮ.starProjection:=by
    apply ContinuousLinearMap.ext;intro x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,Submodule.starProjection_orthogonal_val,map_sub]
    abel
  rw [dec]
  have h:=cross Q P R pr
  have k:=cross P Q R qr
  calc
    _≤‖P.kerᗮ.starProjection.comp Q.ker.starProjection‖+‖P.ker.starProjection.comp Q.kerᗮ.starProjection‖:=norm_sub_le _ _
    _≤2*‖R‖*‖P-Q‖:=by rw [adj];rw [norm_sub_rev Q P] at k;linarith
/-- The Hausdorff bound on any exceptional matrix set carries over to
its actual projected planes with the operator-gap metric. -/
theorem image [MetricSpace A] (Q:A→X→L[ℝ]Y) (R:Y→L[ℝ]X) (right:∀ a y,Q a (R y)=y)
    (K:ℝ≥0) (lip:LipschitzWith K Q) (S:Set A):
    dimH ((fun a=>(Q a).kerᗮ.starProjection) '' S)≤dimH S:=by
  have g:LipschitzWith (⟨2*‖R‖*(K:ℝ),by positivity⟩:ℝ≥0) (fun a=>(Q a).kerᗮ.starProjection):=by
    apply LipschitzWith.of_dist_le_mul;intro a b
    change dist _ _≤(2*‖R‖*K)*dist a b
    rw [dist_eq_norm]
    have h:=lip.dist_le_mul a b
    rw [dist_eq_norm] at h
    exact (gap _ _ R (right a) (right b)).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  exact g.dimH_image_le S
#print axioms gap
#print axioms image
end ConditionalPowers.OriginalPlaneChartMetric
