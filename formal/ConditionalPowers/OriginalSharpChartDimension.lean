import ConditionalPowers.OriginalSharpChartGap
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 800000
open Set Function Metric
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalSharpChartDimension
variable {X Y T:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
/-- Every linear subspace of chart matrices is realized with exactly
its dimension in the true operator-gap metric. The bounded open unit
ball alone is enough for the reverse inequality. -/
theorem lower (H:X→L[ℝ]Y) (D:X→L[ℝ]T) (R:Y→L[ℝ]X) (S:T→L[ℝ]X) (hR:∀ y,H (R y)=y)
    (dR:∀ y,D (R y)=0) (dS:∀ t,D (S t)=t) (V:Submodule ℝ (T→L[ℝ]Y)):
    let Q:=fun a:V=>H+a.val.comp D
    (Module.finrank ℝ V:ℝ≥0∞)≤dimH (range (fun a:V=>(Q a).kerᗮ.starProjection)):=by
  intro Q
  letI : NormedAddCommGroup (T→L[ℝ]Y):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (T→L[ℝ]Y):=ContinuousLinearMap.toNormedSpace
  let B:={a:V | ‖a.val‖<(1:ℝ)}
  let f:=fun a:B=>(Q a.val).kerᗮ.starProjection
  let W:=‖H‖+‖D‖
  have w0:0≤W:=add_nonneg (norm_nonneg _) (norm_nonneg _)
  have norm (a:B):‖Q a.val‖≤W:=by
    have av:‖a.val.val‖≤1:=a.property.le
    calc
      _≤‖H‖+‖a.val.val.comp D‖:=norm_add_le ..
      _≤‖H‖+1*‖D‖:=by gcongr;exact (a.val.val.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right av (norm_nonneg _))
      _=W:=by rw [one_mul]
  have right (a:V) y:Q a (R y)=y:=by change H (R y)+a.val (D (R y))=y;rw [hR,dR,map_zero,add_zero]
  let C:ℝ≥0:=⟨W*(1+‖R‖*W)*‖S‖,by positivity⟩
  have anti:AntilipschitzWith C f:=by
    apply AntilipschitzWith.of_le_mul_dist;intro a b
    change dist a.val.val b.val.val≤(C:ℝ)*dist (f a) (f b)
    rw [dist_eq_norm a.val.val b.val.val,dist_eq_norm (f a) (f b)]
    have equal:a.val.val-b.val.val=(Q a.val-Q b.val).comp S:=by
      apply ContinuousLinearMap.ext;intro x
      change a.val.val x-b.val.val x=(H (S x)+a.val.val (D (S x)))-(H (S x)+b.val.val (D (S x)))
      rw [dS];abel
    have rev:=OriginalSharpChartGap.reverse (Q b.val) (Q a.val) R (right _) (right _)
    change ‖a.val.val-b.val.val‖≤(C:ℝ)*‖f a-f b‖
    rw [equal]
    calc
      _≤‖Q a.val-Q b.val‖*‖S‖:=ContinuousLinearMap.opNorm_comp_le ..
      _≤(‖Q a.val‖*‖f a-f b‖*(1+‖R‖*‖Q b.val‖))*‖S‖:=mul_le_mul_of_nonneg_right rev (norm_nonneg _)
      _≤(W*‖f a-f b‖*(1+‖R‖*W))*‖S‖:=by gcongr <;> exact norm _
      _=(C:ℝ)*‖f a-f b‖:=by dsimp [C];ring
  have nonempty:(interior B).Nonempty:=by
    have op:IsOpen B:=isOpen_lt (continuous_norm.comp (continuous_subtype_val:Continuous (Subtype.val:V→T→L[ℝ]Y))) continuous_const
    rw [op.interior_eq];exact ⟨0,by simp [B]⟩
  have bdim:dimH (univ:Set B)=Module.finrank ℝ V:=by
    rw [←isometry_subtype_coe.dimH_image];simp only [image_univ,Subtype.range_coe];exact Real.dimH_of_nonempty_interior nonempty
  rw [←bdim];apply (anti.le_dimH_image univ).trans (dimH_mono ?_)
  rintro _ ⟨a,_,rfl⟩;exact ⟨a.val,rfl⟩
#print axioms lower
end ConditionalPowers.OriginalSharpChartDimension
