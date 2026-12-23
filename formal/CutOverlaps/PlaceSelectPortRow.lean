import CutOverlaps.PlaceSelectMidFinal
import CutOverlaps.HistoryDiskPosterior
import CutOverlaps.HistoryScanComplete
import CutOverlaps.HistoryStageThree

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ

theorem row_tail (q : Pack A) (i : Fin l) (w v : Word q.R l)
    (later : Clock.tail i v = Clock.tail i w) :
    ∃ L L' S : List A, q.row w = L ++ (q.word (w i) ++ S) ∧
      q.row v = L' ++ (q.word (v i) ++ S) := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    let u : Word q.R l := fun j => w j.succ
    let t : Word q.R l := fun j => v j.succ
    have left : q.row w = q.word (w 0) ++ q.row u := by
      rw [Pack.row,List.ofFn_succ,List.flatten_cons]
      rfl
    have right : q.row v = q.word (v 0) ++ q.row t := by
      rw [Pack.row,List.ofFn_succ,List.flatten_cons]
      rfl
    rw [left,right]
    cases i using Fin.cases with
    | zero =>
      have eq : t = u := by
        funext j
        exact congrFun later ⟨j.succ,by simp⟩
      refine ⟨[],[],q.row u,rfl,?_⟩
      rw [eq,List.nil_append]
    | succ i =>
      have eq : Clock.tail i t = Clock.tail i u := by
        funext j
        exact congrFun later ⟨j.val.succ,by simpa using j.property⟩
      obtain ⟨L,L',S,h,k⟩ := ih i u t eq
      refine ⟨q.word (w 0) ++ L,q.word (v 0) ++ L',S,?_,?_⟩
      · rw [h,List.append_assoc]
      rw [k,List.append_assoc]

theorem across (o : Disks.Window φ I a B n b E H T)
    (short : ∀ u, (q.word u).length ≤ H*n)
    (P : Word q.R l → Z) (report : Scan.Report q φ I P (T*l*n))
    (i : Fin l) {w v : Word q.R l} (same : P v = P w) (later : Clock.tail i v = Clock.tail i w)
    (j : Fin s) {L L' S U W : List A}
    (first : q.word (v i) = Disks.encoded L a (B j) U S)
    (second : q.word (w i) = Disks.encoded L' a (B j) W S)
    (len : (U++a).length ≤ b*n) (len' : (W++a).length ≤ b*n)
    (stamp : o.tag j U = o.tag j W) : o.edge j.val U W := by
  obtain ⟨R,R',Z,rw₀,rv₀⟩ := row_tail q i w v later
  have left : q.row v = Disks.encoded (R'++L) a (B j) U (S++Z) := by
    simp only [rv₀,first,Disks.encoded,List.append_assoc]
  have right : q.row w = Disks.encoded (R++L') a (B j) W (S++Z) := by
    simp only [rw₀,second,Disks.encoded,List.append_assoc]
  apply o.recover (l*n) (Nat.le_mul_of_pos_left n (Nat.zero_lt_of_lt i.isLt))
    j (R'++L) (R++L') U W (S++Z) len len' _ _ stamp
  · rw [←right,Nat.mul_left_comm H l, Nat.mul_comm l]
    exact q.length short w
  rw [←left,←right,←Nat.mul_assoc]
  exact report v w same

end Port

end CutOverlaps.History.Sets
