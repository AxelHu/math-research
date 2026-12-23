import CutOverlaps.PacketGainCancel
import DistinctPressure.Products
import Mathlib.Topology.ContinuousMap.Compact

/-! Uniform distance after a common inner composition. The original
support and its Gibbs law are retained. The metric controls every
evaluation, including an anchor fixed by the common suffix. -/

noncomputable section
open Set Filter Topology
namespace DistinctPressure.PacketGain
open Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] (G : Generators σ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    {n m k : ℕ} {g h : LipEnd unitInterval}

def after (d : LipEnd unitInterval) (u : Scale.Support G.family.system n) :
    C(unitInterval, ℝ) :=
  ⟨evaluate (u.val * d),continuous_evaluate _⟩

include analytic in
theorem after_injective {d : LipEnd unitInterval} (pos : 0 < LipEnd.scale d) :
    Function.Injective (after G (n := n) d) := by
  intro u v eq
  apply Subtype.ext
  apply (cancel_inner G analytic u.property v.property pos).mp
  apply LipEnd.extensional.mpr
  exact fun x => Subtype.ext (ContinuousMap.ext_iff.mp eq x)

abbrev targetMetric (d : Scale.Support G.family.system k) (n : ℕ) :
    MetricSpace (Scale.Support G.family.system n) :=
  MetricSpace.induced (after G d.val)
    (after_injective G analytic (G.family.system.scale_pos d.property)) inferInstance

include analytic

theorem uniform_distance (d : Scale.Support G.family.system k)
    (u v : Scale.Support G.family.system n) {r : ℝ} (hr : 0 ≤ r) :
    letI := targetMetric G analytic d n
    dist u v ≤ r ↔ ∀ x : unitInterval,
      dist (evaluate u.val (d.val • x)) (evaluate v.val (d.val • x)) ≤ r := by
  letI := targetMetric G analytic d n
  exact ContinuousMap.dist_le (f := after G d.val u) (g := after G d.val v) hr

theorem at_anchor (d : Scale.Support G.family.system k)
    (u v : Scale.Support G.family.system n) (z : unitInterval) (fixed : d.val • z = z) :
    letI := targetMetric G analytic d n
    dist (evaluate u.val z) (evaluate v.val z) ≤ dist u v := by
  letI := targetMetric G analytic d n
  simpa only [fixed] using
    (uniform_distance G analytic d u v dist_nonneg).mp le_rfl z

end DistinctPressure.PacketGain
