import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric Filter Topology TopologicalSpace
open scoped ENNReal
namespace ConditionalPowers.OriginalFrostmanCompact
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
/-- One compact weak limit works for *all* open ball tests, without choosing the subsequence or limit separately for uncountably many centres and radii. -/
theorem common {ι:Type*} (O:ι→Set X) (opened:∀ i,IsOpen (O i)) (cap:ι→ℝ≥0∞)
    (μ:ℕ→ProbabilityMeasure X) (eventual:∀ i,∀ᶠ n:ℕ in atTop,(μ n:Measure X) (O i)≤cap i):
    ∃ ν:ProbabilityMeasure X,∀ i,(ν:Measure X) (O i)≤cap i:=by
  let u:Ultrafilter ℕ:=Ultrafilter.of atTop
  let m:=u.map μ
  refine ⟨m.lim,fun i=>?_⟩
  have conv:Tendsto μ (u:Filter ℕ) (𝓝 m.lim):=by
    change map μ (u:Filter ℕ)≤_;rw [←Ultrafilter.coe_map];exact m.le_nhds_lim
  have e:∀ᶠ n in (u:Filter ℕ),(μ n:Measure X) (O i)≤cap i:=
    (eventual i).filter_mono (Ultrafilter.of_le atTop)
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv (opened _)).trans (liminf_le_of_frequently_le e.frequently)
#print axioms common
end ConditionalPowers.OriginalFrostmanCompact
