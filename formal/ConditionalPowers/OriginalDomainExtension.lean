import ConditionalPowers.OriginalGenericRank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
namespace ConditionalPowers.OriginalDomainExtension
variable {F Y:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def extend (O:Set F) (G:F→Y):F→Y:=O.indicator G
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem eq_on {O:Set F} (G:F→Y) {x:F} (hx:x∈O):extend O G x=G x:=indicator_of_mem hx G
omit [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem near {O:Set F} (ou:IsOpen O) (G:F→Y) {x:F} (hx:x∈O):extend O G=ᶠ[𝓝 x]G:=by
  filter_upwards [ou.mem_nhds hx] with y hy using eq_on G hy
theorem analytic {O:Set F} (ou:IsOpen O) {G:F→Y} (an:AnalyticOnNhd ℝ G O):AnalyticOnNhd ℝ (extend O G) O:=
  fun x hx=>(an x hx).congr (near ou G hx).symm
theorem measurable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Y] [BorelSpace Y] {O:Set F} (ou:IsOpen O) {G:F→Y} (an:AnalyticOnNhd ℝ G O):Measurable (extend O G):=by
  classical
  exact (show ContinuousOn G O from fun x hx=>(an x hx).continuousAt.continuousWithinAt).measurable_piecewise (g:=fun _=>0) continuousOn_const ou.measurableSet
theorem rank {O:Set F} (ou:IsOpen O) (G:F→Y):OriginalGenericRank.value (extend O G) O=OriginalGenericRank.value G O:=by
  apply congrArg sSup
  apply Set.image_congr
  intro x hx
  rw [(near ou G hx).fderiv_eq]
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem image (S O:Set F) (G:F→Y):extend O G '' (S∩O)=G '' (S∩O):=by
  apply Set.image_congr;intro x hx;exact eq_on G hx.2
#print axioms measurable
#print axioms rank
end ConditionalPowers.OriginalDomainExtension
