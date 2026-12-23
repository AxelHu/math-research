import CutOverlaps.PacketGainFreshCut
import CutOverlaps.PacketGainFreshRecord
import CutOverlaps.HistoryTailScale

/-! The actual continuation after the gate has the law of a
short random original product applied to an independent
stationary point. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage

variable {o : Source K} {s : ℕ} [NeZero s] (d : Piece G)
    (marks : Fin s → Piece G) (r : Original G o)

def tailPiece (v : Fin s × Word o.A m) : Piece G :=
  d.join (d.join ((marks v.1).join ((r.row v.2).join d)))

def tailAct (u : (Fin s × Word o.A m) × unitInterval) : unitInterval :=
  (tailPiece d marks r u.1).act u.2

omit [NeZero s] in
theorem tail_meas (m : ℕ) : Measurable (tailAct d marks r (m := m)) :=
  measurable_from_prod_countable_right fun v =>
    (CutOverlaps.History.Tail.act_continuous (tailPiece d marks r v)).measurable

def tailLaw (q : Source K) (m : ℕ) : Measure unitInterval :=
  (((coin s).prod (Clock.row o m)).prod q.seedLaw).map (tailAct d marks r)

instance tail_probability (q : Source K) (m : ℕ) :
    IsProbabilityMeasure (tailLaw d marks r q m) := by
  letI := ThreeSegment.row_prob o m
  exact Measure.isProbabilityMeasure_map (tail_meas d marks r m).aemeasurable

omit [NeZero s] in
theorem tail_length {B J R : ℕ} (v : Fin s × Word o.A m)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (short : ∀ a, (r.piece a).length ≤ R) (copies : m ≤ J*n)
    (budget : 4+J*R ≤ B) :
    (tailPiece d marks r v).length ≤ B*n := by
  change d.length + (d.length + ((marks v.1).length + ((r.row v.2).length + d.length))) ≤ _
  have old := (r.row_length short v.2).trans (Nat.mul_le_mul_right _ copies)
  linarith only [old,cut,fixed v.1,Nat.mul_le_mul_right n budget]

end Stage
end DistinctPressure.PacketGain
