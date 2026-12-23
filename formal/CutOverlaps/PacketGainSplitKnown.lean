import CutOverlaps.PacketGainSplitPattern

/-! The strict past and strict future of the lexicographic
product law determine the corresponding physical subwords. -/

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
namespace Pattern
variable {r : Atlas G} (z : r.Reserve) (h : Pattern z.S d l)
    (a b : Fin d → Piece G) (w : Row (Word z.S.A l) d)
local notation "E" => z.positions d l

theorem past_read (i : Fin d) (j : Fin l) (t : Division z.S (h.guard i) j)
    (x : Row (Word z.S.A l) d)
    (eq : ∀ p < toLex (i,j), E w p = E x p) :
    h.past a w i t = h.past a x i t := by
  have all (b : Fin d) (lt : b < i) : w b = x b :=
    funext fun u => eq (toLex (b,u)) (Prod.Lex.left _ _ lt)
  have this := t.before (w i) (x i) fun u lt => eq (toLex (i,u)) (Prod.Lex.right _ lt)
  have early : start (h.step a w) i.val = start (h.step a x) i.val := by
    apply start_same i
    intro b lt
    rw [step,step,all b lt]
  rw [past,past,sent,sent,incoming,incoming,early,this]

theorem future_read (i : Fin d) (j : Fin l) (t : Division z.S (h.guard i) j)
    (x : Row (Word z.S.A l) d)
    (eq : ∀ p > toLex (i,j), E w p = E x p) :
    h.future a w i t = h.future a x i t := by
  have all (b : Fin d) (lt : b > i) : w b = x b :=
    funext fun u => eq (toLex (b,u)) (Prod.Lex.left _ _ lt)
  have this := t.after (w i) (x i) fun u lt => eq (toLex (i,u)) (Prod.Lex.right _ lt)
  have late : h.tail a w i = h.tail a x i := by
    apply rest_same i
    intro b lt
    rw [step,step,all b lt]
  rw [future,future,late,this]

end Pattern
end DistinctPressure.PacketGain.Guarding
