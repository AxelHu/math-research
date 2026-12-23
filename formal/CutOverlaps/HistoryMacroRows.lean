import CutOverlaps.HistoryMacro
import CutOverlaps.HistoryProfilePacket
import CutOverlaps.PacketGainSlotsLaw

/-! Cutting an iid word at deterministic positions keeps its
actual original product and all singleton masses. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

open SlotLaw

def seam (X : Type) (m n : ℕ) : Word X m × Word X n ≃ Word X (m+n) where
  toFun z := Fin.append z.1 z.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd m i))
  left_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  right_inv _ := Fin.append_castAdd_natAdd

def letter (X : Type) : X ≃ Word X 1 where
  toFun x := fun _ => x
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

theorem seam_weight (q : Source K) (u : Word q.A m) (v : Word q.A n) :
    (Clock.row q (m+n)).real {seam q.A m n (u,v)} =
      (Clock.row q m).real {u} * (Clock.row q n).real {v} := by
  rw [row_weight,row_weight,row_weight]
  simp only [Line.Iid.weight,Fin.prod_univ_add,seam,Equiv.coe_fn_mk,
    Fin.append_left,Fin.append_right]

theorem letter_weight (q : Source K) (x : q.A) :
    (Clock.row q 1).real {letter q.A x} = q.ν.real {x} := by
  rw [row_weight]
  simp [Line.Iid.weight,letter]

variable (r : Original G q)

theorem letter_read (x : q.A) : r.row (letter q.A x) = r.piece x := by
  rw [Original.row_last]
  exact Piece.empty_left _

theorem path_add (m n : ℕ) (w : Path q.A) :
    r.path (m+n) w = (r.path m w).join (r.path n (fun j => w (m+j))) := by
  induction n with
  | zero => exact (Piece.empty_right _).symm
  | succ n ih =>
    rw [←Nat.add_assoc,Original.path,ih,Piece.join_assoc]
    congr 1

theorem extended {X : Type} [Nonempty X] (u : Word X m) (i : Fin m) :
    MobiusOverlaps.Cuts.extend u i.val = u i := by
  simpa [block] using congrFun (read_extend u) i

theorem seam_read (u : Word q.A m) (v : Word q.A n) :
    r.row (seam q.A m n (u,v)) = (r.row u).join (r.row v) := by
  let s := seam q.A m n (u,v)
  unfold Original.row
  rw [path_add]
  congr 1
  · apply r.path_depends
    intro i
    refine (extended s (Fin.castAdd n i)).trans ?_
    exact (Fin.append_left u v i).trans (extended u i).symm
  apply r.path_depends
  intro i
  have e := extended s (Fin.natAdd m i)
  rw [Fin.val_natAdd,Nat.cast_add] at e
  exact e.trans ((Fin.append_right u v i).trans (extended v i).symm)

end CutOverlaps.History.Macro
