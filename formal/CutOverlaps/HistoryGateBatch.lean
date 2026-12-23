import CutOverlaps.HistoryGateBlock

/-! Cost and tape for the complete gate, with the genuine finite law.
The two additive tolls cover the terminal word and selection mixture. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)


variable (bridge : Bool × Fin J → Piece G)

theorem fixed_batch (h : Batch D n k a c r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b) (M : ℕ) (s : Index M J) :
    Batch D n (M*(3*k)) a (M*(3*c+b+toll D)+toll D)
      ((endsLaw r M).prod (middleLaw r M)) (fun z => word r bridge M (s,z)) := by
  induction M with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul,zero_add]
    refine ⟨Tape.aux _ _ (fun i => ?_),fun i => ?_,fun i => ?_⟩ <;>
      simp [word_zero,Tail.charge,empty_cost]
  | succ M ih =>
    have g := (triple_batch r bridge h size (s 0)).concat (ih (Fin.tail s))
    rw [Nat.succ_mul,Nat.add_comm (M * (3*k)),Nat.cast_succ,add_mul,one_mul,
      add_comm ((M:ℝ) * _),add_assoc]
    exact g.reindex (peel r M) (peel_weight r M) (fun _ => rfl)

theorem batch [NeZero J] (h : Batch D n k a c r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b) (M : ℕ) :
    Batch D n (M*(3*k)) a (toll D+(M*(3*c+b+toll D)+toll D))
      (law r M J) (word r bridge M) :=
  Batch.mix (fixed_batch r bridge h size M)

end CutOverlaps.History.Gate
