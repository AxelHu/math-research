import CutOverlaps.PacketGainFreshLaw

/-! On a stationary packet path, a finite row after the exposed
prefix and its continuation have the exact conditional product
law needed by the derivative test. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Source
open Cells Angles Components Phase TestGeometry Line Probe

variable {K : Set unitInterval} (q : Source K) {k h l : ℕ}


def nextDraw (k l : ℕ) (w : Path q.A) : Word q.A l × unitInterval :=
  (block 0 l (shift k w),q.seed (shift l (shift k w)))

theorem row_pair (k l : ℕ) :
    MeasurePreserving (fun w => (block 0 k w,q.nextDraw k l w)) q.paths
      ((Clock.row q k).prod ((Clock.row q l).prod q.seedLaw)) := by
  apply forward_split (q := q) k ⟨measurable_block 0 k,rfl⟩ (q.seed_after l) (fun _ _ eq => eq)
  intro x y eq
  apply Prod.ext
  · exact funext fun j => eq _ (by omega)
  · exact q.seed_ahead _ _ fun i hi => eq _ (by omega)

def row_fresh (l : ℕ) (P : Cells (Path q.A)) (read : (words q.A k).refines P) :
    Probe.Fresh q.paths P (Clock.row q l) q.seedLaw := by
  letI := ThreeSegment.row_prob q l
  exact Fresh.from_joint P (block 0 k) (q.nextDraw k l) (q.row_pair k l)
    (fun _ _ h => read _ h.symm)

theorem next_word (w : Path q.A) :
    (q.nextDraw k l w).1 = block k l w := by
  funext j
  simp [nextDraw,block,shift,add_comm]

theorem next_point (w : Path q.A) :
    (q.nextDraw k l w).2 = q.seed (shift (k+l:ℕ) w) := by
  change q.seed (shift l (shift k w)) = _
  congr 1
  funext i
  simp only [shift,Nat.cast_add]
  congr 1
  omega

end DistinctPressure.PacketGain.Source
