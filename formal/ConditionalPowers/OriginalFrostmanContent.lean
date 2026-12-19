import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalFrostmanContent
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
def trunc (p:ℝ) (δ:ℝ≥0∞):OuterMeasure X:=OuterMeasure.mkMetric'.pre (fun S:Set X=>ediam S^p) δ
omit [BorelSpace X] [MeasurableSpace X] in
theorem cap (p:ℝ) {δ:ℝ≥0∞} {S:Set X} (h:ediam S≤δ):(trunc p δ) S≤ediam S^p:=OuterMeasure.mkMetric'.pre_le h
/-- Positive Hausdorff measure supplies an honest positive truncated outer measure. Countable subadditivity and the cap both hold *before* constructing any measure on the compact carrier. -/
theorem start {p:ℝ} {K:Set X} (pos:hausdorffMeasure p K≠0):∃ δ:ℝ≥0∞,0<δ ∧ (trunc p δ) K≠0:=by
  by_contra! fail
  apply pos
  rw [hausdorffMeasure,←OuterMeasure.coe_mkMetric]
  rw [OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.iSup_apply]
  simp only [OuterMeasure.iSup_apply]
  exact nonpos_iff_eq_zero.mp (iSup_le fun δ=>iSup_le fun hd=>(fail δ hd).le)
variable {A:Type*} [Fintype A]
omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The capacity attached to a node is truncated Hausdorff content on the actual set of points in it; the real weights obey the finite tree cut inequality. -/
theorem cut (M:OuterMeasure X) (S:List A→Set X)
    (refines:∀ w,S w⊆⋃ a:A,S (a::w)) (fin:∀ w,M (S w)≠⊤) (w:List A):
    (M (S w)).toReal≤∑ a:A,(M (S (a::w))).toReal:=by
  have bd:M (S w)≤∑ a:A,M (S (a::w)):=(measure_mono (μ:=M) (refines w)).trans (by simpa only [tsum_fintype] using measure_iUnion_le (μ:=M) (fun a:A=>S (a::w)))
  have h:=ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun a _=>fin _) bd
  rwa [ENNReal.toReal_sum (fun a _=>fin _)] at h
#print axioms start
#print axioms cut
end ConditionalPowers.OriginalFrostmanContent
