import CutOverlaps.PlaceSelectWatchSeed

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure DistinctPressure.PacketGain TestGeometry
variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "run" => RealMultipliers.word φ

def nextDraw (k l : ℕ) (w : Path q.R) : Word q.R l × K :=
  (block 0 l (shift k w),q.seed p (shift l (shift k w)))

theorem row_pair (k l : ℕ) :
    MeasurePreserving (fun w => (block 0 k w,q.nextDraw p k l w)) q.paths
      ((q.roll k).prod ((q.roll l).prod (q.seedLaw p))) := by
  apply q.forward_split k (q.roll_map k) (q.seed_after p l) (fun _ _ eq => eq)
  intro x y eq
  apply Prod.ext
  · exact funext fun j => eq _ (by omega)
  · exact q.seed_ahead p _ _ fun i hi => eq _ (by omega)

def row_fresh (l : ℕ) (P : Cells (Path q.R)) (read : (CutOverlaps.words q.R k).refines P) :
    Probe.Fresh q.paths P (q.roll l) (q.seedLaw p) :=
  Probe.Fresh.from_joint P (block 0 k) (q.nextDraw p k l) (q.row_pair p k l)
    (fun _ _ h => read _ h.symm)

theorem next_word (w : Path q.R) :
    (q.nextDraw p k l w).1 = block k l w := by
  funext j
  simp [nextDraw,block,shift,add_comm]

theorem next_point (w : Path q.R) :
    (q.nextDraw p k l w).2 = q.seed p (shift (k+l:ℕ) w) := by
  change q.seed p (shift l (shift k w)) = _
  congr 1
  funext j
  simp only [shift,Nat.cast_add]
  congr 1
  omega

omit [Fintype A] in
theorem joint (k l : ℕ) :
    MeasurePreserving (fun w => (block 0 k w,block 0 l (shift k w))) q.paths
      ((q.roll k).prod (q.roll l)) := by
  apply q.forward_split k (q.roll_map k) (q.roll_map l) (fun _ _ eq => eq)
  intro x y eq
  exact funext fun j => eq _ (by omega)

end Pack

end CutOverlaps.History.Sets
