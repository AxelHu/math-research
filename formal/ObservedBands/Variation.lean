import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! The total variation conclusion uses a uniform approximation, not
only weak convergence or absolute continuity of the limiting law. -/

namespace ObservedBands

open Filter Topology
variable {X : Type*} [PseudoMetricSpace X]

/-- The approximation and convergence on a finite core may have arbitrary
moduli depending on the core. Works in the total variation metric. -/
theorem uniform_core {z : ℕ → X} {x : X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (y : X) (w : ℕ → X),
      Tendsto w atTop (𝓝 y) ∧ dist x y ≤ ε ∧
      ∀ᶠ n in atTop, dist (z n) (w n) ≤ ε) :
    Tendsto z atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,w,hc,hx,hw⟩ := h (ε/3) (by linarith)
  filter_upwards [hw, Metric.tendsto_nhds.mp hc (ε/3) (by linarith)] with n hn hv
  rw [dist_comm] at hx
  linarith only [dist_triangle (z n) (w n) x,
    dist_triangle (w n) y x,hn,hv,hx]

/-- A geometric-free variant: any common vanishing tail in a band
telescope gives convergence of the original measures. -/
theorem telescope {z : ℕ → X} {x : X}
    (w : ℕ → ℕ → X) (y : ℕ → X) (r : ℕ → ℝ)
    (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (hz : ∀ i, Tendsto (fun m => w m i) atTop (𝓝 (z i)))
    (hs : ∀ m, Tendsto (w m) atTop (𝓝 (y m)))
    (h : ∀ n m, n ≤ m → ∀ i, dist (w m i) (w n i) ≤ r n) :
    Tendsto z atTop (𝓝 x) := by
  apply uniform_core
  intro ε he
  obtain ⟨n,hn,hc⟩ := ((Metric.tendsto_nhds.mp hy ε he).and
    (hr.eventually (gt_mem_nhds he))).exists
  refine ⟨y n, w n, hs n, by rw [dist_comm];exact hn.le,Eventually.of_forall ?_⟩
  intro i
  apply le_of_tendsto ((hz i).dist (tendsto_const_nhds (x := w n i)))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact le_trans (h n m hm i) (le_of_lt hc)

end ObservedBands
