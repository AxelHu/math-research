import CutOverlaps.PlaceSelectWatchSight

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
variable [Nonempty X] {z x : ℝ} {w : ℕ}
local notation "Y" => (Subtype.val : K → ℂ)

omit [Nonempty X] in
theorem width (short : l ≤ k) (w : Path q.R) (u : Row X k) :
    period ((d.P*(L+L))*(n*k)) ≤
      Locate.attr φ (Locate.join (s.array k w) (q.after k l w) u) := by
  apply le_trans _ (d.slope _ (d.base.sys.sub d.origin)).1
  apply Jet.anti
  rw [Locate.join,List.length_append,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,←Nat.mul_assoc]
  exact Nat.add_le_add (s.size _ _) ((q.length s.bound _).trans
    (Nat.mul_le_mul_left _ short))

end Shield.Layout

end CutOverlaps.History.Sets
