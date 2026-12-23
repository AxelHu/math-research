import CutOverlaps.PlaceSelectWatchLocate

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield.Layout
open DistinctPressure DistinctPressure.PacketGain CollisionSum Cells Decision

variable {M L j l₀ u v h N T B E J : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ}
    {a : Target φ I M n X} {q : Pack A} {W : Plan φ I M} (s : Layout W a q μ l₀ L)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {C t y ε θ : ℝ} {c : Locate.Atlas I V}

local notation "run" => RealMultipliers.word φ

variable {β : ℝ} {P : Cells (Path q.R)}
    {σ : Probe.Sampling q.paths P (q.roll j) (q.seedLaw d.base) β}
    (g : Lens.Gate φ I σ.screen.label N T C)

local notation "Y" => (Subtype.val : K → ℂ)

theorem prediction (eq : g.word = q.row)
    (draw : σ.sample = q.nextDraw d.base (k+l) j)
    {w z : Path q.R} (hz : z ∈ ((s.reveal k u).pair (q.later k l)).atPoint w) :
    (g.forecast Y ∘ Locate.join (s.array k w) (q.after k l w)) (s.targets k z)
      (σ.sample z).1 (σ.sample z).2 = q.point φ z := by
  have same : q.after k l z = q.after k l w := congrArg q.row
    (show block 0 l (shift k z) = block 0 l (shift k w) from hz.2)
  have front : s.array k z (s.targets k z) = q.row (block 0 k z) := (s.row _).symm
  rw [Function.comp_apply,Locate.join,←s.array_eq hz.1,front,←same,
    Lens.Gate.forecast,eq,draw]
  exact q.forecast d.base k l j z

theorem seen (eq : g.word = q.row)
    (draw : σ.sample = q.nextDraw d.base (k+l) j) (w : Path q.R) :
    Lens.Reports σ ((q.later k (l+j)).pair (q.location d.base v)) (((s.reveal k u).pair (q.later k l)).atPoint w) (s.targets k)
      (g.forecast Y ∘ Locate.join (s.array k w) (q.after k l w)) (Locate.error v 0) := by
  intro z hz y hy same
  constructor
  · rw [draw]
    exact q.visible d.base same.1
  rw [s.prediction d g eq draw hz,s.prediction d g eq draw hy]
  apply lt_of_le_of_lt (q.location_dist d.base same.2)
  exact mul_lt_mul_of_pos_right (by norm_num) (period_pos _)

end Shield.Layout

end CutOverlaps.History.Sets
