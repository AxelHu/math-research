import CutOverlaps.PlaceSelectWatchForecast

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

def targets (k : ℕ) (w : Path q.R) : Row X k := s.target ∘ block 0 k w

def array (k : ℕ) (w : Path q.R) : Row X k → List A :=
  s.product (s.key ∘ block 0 k w)

omit [Fintype A] in
theorem targets_known : Indexing (CutOverlaps.words q.R k) (s.targets k) :=
  fun _ _ same => congrArg (fun w => s.target ∘ w) same

omit [Fintype A] in
theorem array_eq {w z : Path q.R} (same : z ∈ (s.reveal k u).atPoint w) :
    s.array k z = s.array k w :=
  congrArg s.product ((s.reveal_at _ _ _).mp same).1

include d in
theorem decides : Probe.Determines (s.reveal k u) (s.actual d.base k v) (s.targets k) := by
  intro w z same equal
  change s.report d.base k v (s.key ∘ block 0 k z) (s.targets k z) =
    s.report d.base k v (s.key ∘ block 0 k w) (s.targets k w)
  rw [((s.reveal_at _ _ _).mp same).1,equal]

theorem separated (live : 1 ≤ M) {w w₀ z : Path q.R}
    (one : w ∈ (s.reveal k u).atPoint w₀)
    (two : z ∈ (s.reveal k u).atPoint w₀)
    (near : ∀ a ∈ I, dist (run (s.array k w₀ (s.targets k w)) a)
      (run (s.array k w₀ (s.targets k z)) a) ≤ period (v+M*(n*k)+1)) :
    z ∈ (s.actual d.base k v).atPoint w := by
  change s.report d.base k v (s.key ∘ block 0 k z) (s.targets k z) =
    s.report d.base k v (s.key ∘ block 0 k w) (s.targets k w)
  rw [((s.reveal_at _ _ _).mp one).1,((s.reveal_at _ _ _).mp two).1]
  by_contra ne
  obtain ⟨a,ha,far⟩ := s.gap d.base live (Ne.symm ne)
  exact far.not_ge ((near _ ha).trans (by linarith only [period_pos (v+M*(n*k)+1)]))

include d in
theorem together (live : 1 ≤ M) {w w₀ z : Path q.R}
    (one : w ∈ (s.reveal k u).atPoint w₀) (two : z ∈ (s.reveal k u).atPoint w₀)
    (x : ℂ) (hx : x ∈ I) :
    dist (run (s.array k w₀ (s.targets k w)) x)
      (run (s.array k w₀ (s.targets k z)) x) ≤ k*period u := by
  exact s.nearby d.base live _ (x := s.targets k w) (y := s.targets k z)
    (t := u) (fun j => (((s.reveal_at _ _ _).mp two).2 j).trans
      (((s.reveal_at _ _ _).mp one).2 j).symm) hx

end Shield.Layout

end CutOverlaps.History.Sets
