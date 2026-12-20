import Mathlib.MeasureTheory.Measure.Support
import SliceOscillations.Distribution.Frequencies

/-! For a weakly convergent empirical sequence, the support of the
limit is precisely the set visited with positive lower frequency in
every open ball. Weak convergence makes lower and upper frequencies
equivalent for this support test. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Clusters

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Frequencies

variable {μ : ProbabilityMeasure ℝ} {a : ℕ → ℝ}

def lower (a : ℕ → ℝ) (s : Set ℝ) := liminf (fun n => raw a n s) atTop

def upper (a : ℕ → ℝ) (s : Set ℝ) := limsup (fun n => raw a n s) atTop

theorem visits (w : Tendsto (series a) atTop (𝓝 μ)) {t : ℝ}
    (h : t ∈ (μ : Measure ℝ).support) {δ : ℝ} (p : 0 < δ) :
    0 < lower a (ball t δ) :=
  ((Measure.mem_support_iff_forall _).mp h _ (ball_mem_nhds _ p)).trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto w isOpen_ball)

theorem rare (w : Tendsto (series a) atTop (𝓝 μ)) {s : Set ℝ}
    (c : IsClosed s) (z : (μ : Measure ℝ) s = 0) : upper a s = 0 := by
  refine le_antisymm ?_ bot_le
  exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w c).trans_eq z

theorem characterize (w : Tendsto (series a) atTop (𝓝 μ)) (t : ℝ) :
    (t ∈ (μ : Measure ℝ).support ↔ ∀ δ : ℝ, 0 < δ → 0 < lower a (ball t δ)) ∧
    (t ∈ (μ : Measure ℝ).support ↔ ∀ δ : ℝ, 0 < δ → 0 < upper a (ball t δ)) := by
  have stronger : (∀ δ : ℝ, 0 < δ → 0 < lower a (ball t δ)) →
      ∀ δ : ℝ, 0 < δ → 0 < upper a (ball t δ) :=
    fun h δ p => (h δ p).trans_le (liminf_le_limsup (u := fun n => raw a n (ball t δ)))
  have back : (∀ δ : ℝ, 0 < δ → 0 < upper a (ball t δ)) → t ∈ (μ : Measure ℝ).support := by
    intro h
    refine (Measure.mem_support_iff_forall _).mpr fun U u => ?_
    obtain ⟨δ,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
    refine (h δ p).trans_le (le_trans ?_ (measure_mono s))
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w
      isClosed_closedBall)
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      measure_mono (μ := raw a n) Metric.ball_subset_closedBall)
  have forward := fun h δ p => visits w (t := t) h (δ := δ) p
  exact ⟨⟨forward,back ∘ stronger⟩,⟨stronger ∘ forward,back⟩⟩

end SliceOscillations.Distribution.Clusters
