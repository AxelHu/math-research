import CutOverlaps.PacketGainLongCandidate

/-! Predicting the stationary point after the candidate
product, the independent gate packets and the tail. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


theorem row (k : ℕ) (w : Path q.A) (t : unitInterval) :
    ((r.row (block 0 k w)).act t:ℝ) = composeMaps q.f k w t :=
  (r.row_action _ _).symm.trans (congrFun (read_product q.f k w) t)

theorem product (inv : ∀ a, put (g a) (u a) = a) (w : Path q.A) (t : unitInterval) :
    ((candidate r put g k l w (q.targets u k w)).act t:ℝ) = composeMaps q.f (k+l) w t := by
  rw [candidate,rebuild r put g u inv,Piece.join_act,row,after,row,compose_add]
  rfl

theorem forecast (inv : ∀ a, put (g a) (u a) = a) (w : Path q.A) :
    Probe.eval (candidate r put g k l w (q.targets u k w))
      (fun z : Word q.A j => r.row z) (q.nextDraw (k+l) j w) = (q.seed w:ℝ) := by
  have eq : (r.row (q.nextDraw (k+l) j w).1).act (q.nextDraw (k+l) j w).2 =
      q.seed (shift (k+l:ℕ) w) := by
    apply Subtype.ext
    exact (row r j (shift (k+l:ℕ) w) _).trans (q.seed_row _ j).symm
  rw [Probe.eval,Piece.word_eq,eq,Piece.word_eq,product r put g u inv,q.seed_row w (k+l)]

theorem later_read (q : Source K) (k l j : ℕ) :
    (q.later k (l+j)).refines (q.later k l) := by
  intro w y same
  exact ((Chunk.split (A := q.A) l j) (shift k w) same).1

theorem later_gate (q : Source K) {w y : Path q.A} (same : y ∈ (q.later k (l+j)).atPoint w) :
    (q.nextDraw (k+l) j y).1 = (q.nextDraw (k+l) j w).1 := by
  have h : block 0 j (shift l (shift k y)) = block 0 j (shift l (shift k w)) :=
    ((Chunk.split (A := q.A) l j) (shift k w) same).2
  have eq (w : Path q.A) : shift l (shift k w) = shift (k+l:ℕ) w := by
    funext i
    simp only [shift,Nat.cast_add]
    congr 1
    omega
  rw [eq,eq] at h
  exact h

end LongRow
end DistinctPressure.PacketGain
