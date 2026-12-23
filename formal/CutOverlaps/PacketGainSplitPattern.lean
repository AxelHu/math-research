import CutOverlaps.PacketGainSplitRows
import CutOverlaps.PacketGainSplitWord

/-! A fixed outer piece, a target, and a guard in every row
position. This model includes the last guard. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {d l k m : ℕ} {S : SlotLaw G}
open CollisionSum

structure Pattern (S : SlotLaw G) (d l : ℕ) where
  outer : Fin d → Piece G
  guard : Fin d → Word S.A l → Piece G
  free : ∀ i, S.Placed (guard i)

namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → Piece G) (w : Row (Word S.A l) d)

def step (i : Fin d) := (h.outer i).join ((a i).join (h.guard i (w i)))

def incoming (i : Fin d) := (start (h.step a w) i.val).join (h.outer i)

def sent (i : Fin d) := (h.incoming a w i).join (a i)

def endAt (i : Fin d) := (h.sent a w i).join (h.guard i (w i))

def tail (i : Fin d) := rest (h.step a w) (i.val+1)

def product := pack (List.ofFn (h.step a w))

theorem arrived (i : Fin d) : start (h.step a w) (i.val+1) = h.endAt a w i := by
  rw [start_next]
  simp only [endAt,sent,incoming,step,Piece.join_assoc]

theorem factor (i : Fin d) :
    h.product a w = (h.endAt a w i).join (h.tail a w i) := by
  rw [product,pack_at _ (i.val+1),h.arrived,tail]

def past (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (h.sent a w i).join (t.pre (w i))

def next (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (h.past a w i t).join (S.letter (w i j))

def future (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (t.post (w i)).join (h.tail a w i)

theorem stepAt (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :
    h.endAt a w i = (h.next a w i t).join (t.post (w i)) := by
  rw [endAt,t.split]
  simp only [next,past,Piece.join_assoc]

theorem split (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :
    h.product a w = (h.next a w i t).join (h.future a w i t) := by
  rw [h.factor _ _ i,h.stepAt _ _ i t,Piece.join_assoc,future]

theorem measure (cap : ∀ i, (h.step a w i).length ≤ m) (n : ℕ) (lt : n ≤ d) :
    (start (h.step a w) n).length ≤ m*n := by
  induction n with
  | zero => simp [start_zero,Piece.empty]
  | succ n ih =>
    rw [start_next (h.step a w) ⟨n,lt⟩,Nat.mul_succ]
    exact Nat.add_le_add (ih (by omega)) (cap _)

theorem length (cap : ∀ i, (h.step a w i).length ≤ m) :
    (h.product a w).length ≤ m*d := by
  have eq := h.measure a w cap d le_rfl
  unfold start at eq
  rw [List.take_of_length_le (by simp)] at eq
  exact eq

end Pattern
end DistinctPressure.PacketGain.Guarding
