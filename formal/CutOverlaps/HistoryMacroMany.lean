import CutOverlaps.HistoryMacroPacking

/-! Repeating two independent arrays preserves the packing, with the
observed and hidden coordinates still in separate arrays. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

variable {r : Original G q}

def head (X Y : Type) (m : ℕ) :
    (Word X (m+1) × Word Y (m+1)) ≃ (X × Y) × Word X m × Word Y m where
  toFun z := ((z.1 0,z.2 0),Fin.tail z.1,Fin.tail z.2)
  invFun w := (Fin.cons w.1.1 w.2.1,Fin.cons w.1.2 w.2.2)
  left_inv z := by simp only [Fin.cons_self_tail]
  right_inv w := by simp only [Fin.cons_zero,Fin.tail_cons]

abbrev paired (μ : Measure X) (ν : Measure Y) (m : ℕ) :=
  (GroupGain.copies μ m).prod (GroupGain.copies ν m)

def collectRows (F : X × Y → Piece G) (m : ℕ) (z : Word X m × Word Y m) :=
  Gate.series fun i => F (z.1 i,z.2 i)

theorem head_weight (z : Word X (m+1) × Word Y (m+1)) :
    (paired μ ν (m+1)).real {z} =
      ((μ.prod ν).prod (paired μ ν m)).real {head X Y m z} := by
  obtain ⟨x,y⟩ := z
  rw [paired,prod_weight,Gate.copies_step,Gate.copies_step]
  simp only [head,Equiv.coe_fn_mk,paired,prod_weight]
  ring

namespace Packing

variable {F : X × Y → Piece G}

def empty (r : Original G q) (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (F : X × Y → Piece G) :
    Packing r 0 (paired μ ν 0) (collectRows F 0) where
  put := {
    toFun := fun _ i => Fin.elim0 i
    invFun := fun _ => (fun i => Fin.elim0 i,fun i => Fin.elim0 i)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  mass := by
    rintro ⟨x,y⟩
    rw [paired,prod_weight,SlotLaw.row_weight]
    simp [GroupGain.copies,measureReal_def,Measure.pi_singleton,Line.Iid.weight]
  shape _ := rfl

def many (h : Packing r n (μ.prod ν) F) (m : ℕ) :
    Packing r (m*n) (paired μ ν m) (collectRows F m) := by
  induction m with
  | zero =>
    rw [zero_mul]
    exact empty r μ ν F
  | succ m ih =>
    have w := h.join ih
    have g : Packing r (n+m*n) (paired μ ν (m+1)) (collectRows F (m+1)) :=
      w.reindex (head X Y m) head_weight (fun _ => rfl)
    exact g.resize (by rw [Nat.succ_mul,Nat.add_comm])

end Packing
end CutOverlaps.History.Macro
