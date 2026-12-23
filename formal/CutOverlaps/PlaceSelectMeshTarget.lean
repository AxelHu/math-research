import CutOverlaps.PlaceSelectMeshObserved
import CutOverlaps.DyadicScales

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield.Target
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} (a : Target φ I M n X)

def score (μ : X → ℝ) (t : ℝ) := entropy μ (a.tag (depth t))

def classes (t : ℝ) : ℝ := occupied (a.tag (depth t))

theorem score_mono (pos : ∀ x, 0 < μ x) : Monotone (a.score μ) := by
  intro x y h
  apply entropy_mono pos
  intro i j eq
  rw [a.parent (depth_mono h) i, a.parent (depth_mono h) j,eq]

theorem exact_score (μ : X → ℝ) : ∃ t : ℝ, ∀ x, t ≤ x → a.score μ x = entropy μ id := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  have top : Tendsto depth atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [Scale.resolution_top.eventually (eventually_ge_atTop (k:ℝ))] with t h
    exact Nat.cast_le.mp (h.trans (depth_ge _))
  have small : Tendsto (fun x => period (depth x)/(M:ℝ)^n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using
      (CutOverlaps.Ball.periods_zero.comp top).div_const ((M:ℝ)^n)
  obtain ⟨t,live⟩ := eventually_atTop.1 (Scale.labels_eventually_exact (X := X) small)
  exact ⟨t,fun x hx => entropy_same μ fun _ _ => (live x hx).eq_iff⟩

theorem classes_bound (x : ℝ) : a.classes x ≤ (M:ℝ)^n := by
  unfold classes
  exact_mod_cast (occupied_le _).trans a.card

theorem layer (μ : X → ℝ) {x : ℝ} (pos : 0 ≤ x) :
    conditional μ (a.tag (depth x)) (a.tag (depth (2*x))) =
      a.score μ (2*x) - a.score μ x := by
  refine conditional_of_refinement μ _ _ ?_
  intro u v eq
  have h := depth_mono (show x ≤ 2*x by linarith only [pos])
  rw [a.parent h v,a.parent h u,eq]

theorem last (μ : X → ℝ) (x : ℝ) :
    conditional μ (a.tag (depth x)) id = entropy μ id - a.score μ x :=
  conditional_of_refinement μ _ _ (fun _ _ h => congrArg (a.tag _) h)

end Shield.Target

end CutOverlaps.History.Sets
