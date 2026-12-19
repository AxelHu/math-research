import ConditionalPowers.OriginalStarSpan
import Mathlib.Tactic
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ConditionalPowers.OriginalAnalyticStarRows
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
def dotRow (G:X→Y) (x z:X):Module.Dual ℝ X:=((innerSL ℝ (G z)).comp (fderiv ℝ G x)).toLinearMap
def normRow (G:X→Y) (J:Y→Y→L[ℝ]ℝ) (x z:X):Module.Dual ℝ X:=((J (G x-G z)).comp (fderiv ℝ G x)).toLinearMap
def differences (A:Set X) (R:X→Module.Dual ℝ X):Submodule ℝ (Module.Dual ℝ X):=
  Submodule.span ℝ {f|∃ z∈A,∃ z'∈A,f=R z-R z'}
/-- The affine direction space of original dot-product rows on every
nonempty open pin patch of definition is exactly row(dG_x). -/
theorem dot_span {U A:Set X} (o:IsOpen U) (con:IsPreconnected U) (oa:IsOpen A) (ne:A.Nonempty) (sub:A⊆U)
    (G:X→Y) (hg:AnalyticOnNhd ℝ G U) (x:X) (hx:x∈U):
    differences A (dotRow G x)=(fderiv ℝ G x).toLinearMap.dualMap.range:=by
  apply OriginalStarSpan.span
  · intro z _ w hw;change ⟪G z,fderiv ℝ G x w⟫=0;rw [hw,inner_zero_right]
  · intro w hw;apply OriginalStarSpan.patch A oa ne
    intro z hz c hc;apply OriginalStarSpan.dot_nonconstant G o con hg hx (sub hz) w hw c
    exact hc.mono fun p hp=>by rw [real_inner_comm];exact hp
/-- The same spanning conclusion for squared norm edges including
possible coincidences between the patch and the central point. The
line-analytic continuation across zeros is the existing through-zero
result; no analyticity of the full row at zero is assumed. -/
theorem norm_span {U A:Set X} (o:IsOpen U) (con:IsPreconnected U) (oa:IsOpen A) (ne:A.Nonempty) (sub:A⊆U)
    (G:X→Y) (hg:AnalyticOnNhd ℝ G U) (x:X) (hx:x∈U) (Q:Y→ℝ) (J:Y→Y→L[ℝ]ℝ)
    (hQ:∀ (a:ℝ) (v:Y),Q (a • v)=a^2*Q v) (h0:∀ v,Q v=0 ↔ v=0)
    (an:∀ v:Y,v≠0 → AnalyticAt ℝ J v) (hd:∀ v:Y,HasFDerivAt Q (J v) v):
    differences A (normRow G J x)=(fderiv ℝ G x).toLinearMap.dualMap.range:=by
  apply OriginalStarSpan.span
  · intro z _ w hw;change J (G x-G z) (fderiv ℝ G x w)=0;rw [hw,map_zero]
  · intro w hw;apply OriginalStarSpan.patch A oa ne;intro z hz c hc
    apply ConditionalPowers.patch_nonconstant o con hQ h0 an hd hg hx (sub hz) w hw (-c)
    filter_upwards [hc] with p hp
    have e:G p-G x=(-1:ℝ) • (G x-G p):=by rw [neg_one_smul,neg_sub]
    rw [e,ProductFibres.degree_two_derivative hQ hd,ContinuousLinearMap.smul_apply,neg_one_smul]
    exact congrArg Neg.neg hp
#print axioms dot_span
#print axioms norm_span
end ConditionalPowers.OriginalAnalyticStarRows
