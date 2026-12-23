import CutOverlaps.HistoryTailTape

/-! The explicit finite realization of a tape of independent restarts,
and closure under inserting random prefixes. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

def Slot.mean (S : Slot D n a s c) : Test G := fun g => ∑ i, S.w i * g (S.piece i)

theorem Slot.tape (S : Slot D n a s c) : Tape D n a s c S.mean := by
  have h := Tape.put S (k := 0) (e := 0) (tail := fun _ => pure (Piece.empty G))
    (fun _ => Tape.nil le_rfl)
  have e : S.follow (fun _ => pure (Piece.empty G)) = S.mean := by
    funext g
    simp only [follow,pure,Piece.empty_right,mean]
  rwa [e,Nat.add_zero,add_zero] at h

namespace Sep
variable (p : Sep D a)

def stopped (pos : 0 ≤ a) (n : ℕ) : Slot D n (a*n) 1 (p.extra+toll D) where
  A := (p.stop n).A
  w := (p.stop n).w
  nn i := ((p.stop n).positive i).le
  total := (p.stop n).total
  piece := (p.stop n).piece
  single := le_rfl
  extra := add_nonneg p.extra_nn (toll_nn _)
  deep i := by simpa only [Nat.cast_one,one_mul] using (p.cost n i).1
  width i := by
    rw [Nat.cast_one,one_mul,←add_assoc]
    exact add_le_add_left (p.cost n i).2 _
  light _ := p.light pos n
  gap _ i j ne x y := by
    rw [←add_assoc]
    exact p.stop_gap n i j ne x y

theorem tape (pos : 0 ≤ a) (n k : ℕ) :
    Tape D n (a*n) k (k*(p.extra+toll D)) (p.restart n k).avg := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,restart]
    have h : (Draw.unit G).avg = pure (Piece.empty G) := funext Draw.avg_unit
    rw [h]
    exact .nil le_rfl
  | succ k ih =>
    have h : (p.restart n (k+1)).avg = join (p.stop n).avg (p.restart n k).avg := by
      rw [restart]
      exact funext (Draw.avg_append _ _)
    rw [h,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*(p.extra+toll D)),Nat.add_comm]
    exact (p.stopped pos n).tape.concat ih

end Sep

theorem Tape.fixed (U : Piece G) (size : charge D U ≤ c) :
    Tape D n a 0 c (pure U) := by
  let S : Slot D n a 0 c := {
    A := Unit
    w := fun _ => 1
    nn := fun _ => zero_le_one
    total := by simp
    piece := fun _ => U
    single := Nat.zero_le _
    extra := (charge_nn D U).trans size
    deep := fun _ => by simpa using cost_nn U
    width := fun _ => by simpa using size
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  have eq : S.mean = pure U := by
    funext g
    simp [S,Slot.mean,pure]
  exact eq ▸ S.tape

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] (ν : Measure A) [IsProbabilityMeasure ν]

theorem Tape.aux (P : A → Piece G) (size : ∀ i, charge D (P i) ≤ c) :
    Tape D n a 0 c (expect ν P) := by
  let S : Slot D n a 0 c := {
    A := A
    w := fun i => ν.real {i}
    nn := fun _ => measureReal_nonneg
    total := by simp
    piece := P
    single := Nat.zero_le _
    extra := (charge_nn D _).trans (size (Classical.arbitrary _))
    deep := fun i => by simpa using cost_nn (P i)
    width := fun i => by simpa using size i
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  exact S.tape

theorem Tape.mix {Q : A → Test G} (good : ∀ i, Tape D n a k c (Q i)) :
    Tape D n a k (toll D+c) (fun g => ∑ i, ν.real {i} * Q i g) := by
  let S : Slot D n a 0 (toll D) := {
    A := A
    w := fun i => ν.real {i}
    nn := fun _ => measureReal_nonneg
    total := by simp
    piece := fun _ => Piece.empty G
    single := Nat.zero_le _
    extra := toll_nn D
    deep := fun _ => by simp [empty_cost]
    width := fun _ => by simp [charge,empty_cost]
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  have eq : S.follow Q = (fun g => ∑ i, ν.real {i} * Q i g) := by
    funext g
    simp only [Slot.follow,S,Piece.empty_left]
  have h := Tape.put S (tail := Q) good
  rwa [eq,Nat.zero_add] at h

end CutOverlaps.History.Tail
