import CutOverlaps.ClockPacketInsert

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Pressure Pressure.Interval History.Cylinder
open History.Tail (toll toll_nn cost_length)
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (D : Distortion.Data G.map Line.segment)

def depth (P : Piece G) (r : Original G q) (w : Word q.A m) :=
  History.Tail.charge D (P.join (r.row w))

theorem longer (P : Piece G) {x y : Word q.A m} {L : ℝ}
    (le : ∀ i, (r.piece (x i)).cost + L ≤ (r.piece (y i)).cost) :
    depth D P r x + m*(L-toll D) - toll D ≤ depth D P r y := by
  have induct (n : ℕ) (v w : Path q.A)
      (each : ∀ i : Fin n, (r.piece (v i.val)).cost + L ≤ (r.piece (w i.val)).cost) :
      (r.path n v).cost + n*(L-toll D) ≤ (r.path n w).cost := by
    induction n with
    | zero => simp [Original.path]
    | succ n ih =>
      have prev := ih (fun i => each i.castSucc)
      have end' : (r.piece (v n)).cost + L ≤ (r.piece (w n)).cost := each (Fin.last n)
      rw [Original.path,Original.path,Nat.cast_succ]
      unfold toll at *
      linarith only [prev,end',(r.path n v).cost_upper D (r.piece (v n)),
        (r.path n w).cost_lower (r.piece (w n))]
  have rows : (r.row x).cost + m*(L-toll D) ≤ (r.row y).cost := by
    refine induct _ _ _ ?_
    intro i
    have atx : MobiusOverlaps.Cuts.extend x i.val = x i := by
      simpa only [block,Nat.cast_zero,zero_add] using congrFun (read_extend x) i
    have aty : MobiusOverlaps.Cuts.extend y i.val = y i := by
      simpa only [block,Nat.cast_zero,zero_add] using congrFun (read_extend y) i
    rw [atx,aty]
    exact le i
  unfold depth History.Tail.charge toll
  unfold toll at rows
  linarith only [rows,P.cost_upper D (r.row x),P.cost_lower (r.row y)]

theorem depth_cost (P : Piece G) (r : Original G q) (w : Word q.A m)
    {N n : ℕ} (le : ∀ a, (r.piece a).length ≤ N*n) :
    depth D P r w ≤ P.cost + (scaleCap G N:ℝ)*m*n + 2*toll D := by
  have a := Nat.cast_le (α := ℝ) |>.mpr (r.row_length le w)
  rw [Nat.cast_mul,Nat.cast_mul] at a
  have high : (N:ℝ)*(-Pressure.bits G.lo) ≤ scaleCap G N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have e := mul_le_mul_of_nonneg_right a (generator_cost_nn G)
  have t := mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (m:ℝ)*n)
  unfold depth History.Tail.charge toll
  linarith only [P.cost_upper D (r.row w),cost_length (r.row w),e,t]

end DistinctPressure.PacketGain.Clock
