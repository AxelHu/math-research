import CutOverlaps.HistoryTailPacket
import CutOverlaps.GroupGainBatch

/-! The finite records for the gate. Fixed selector data and the two
families of outer records form the environment. The middle records
remain available as independent common randomness. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)

abbrev Index (M J : ℕ) := Fin M → Bool × Fin J

abbrev Ends (M : ℕ) := Fin M → r.A × r.A

abbrev Middle (M : ℕ) := Fin M → r.A

abbrev Records (M J : ℕ) := Index M J × Ends r M × Middle r M

abbrev indexLaw (M J : ℕ) := GroupGain.copies (GroupGain.coin.prod (Cylinder.coin J)) M

abbrev endsLaw (M : ℕ) := GroupGain.copies (r.ν.prod r.ν) M

abbrev middleLaw (M : ℕ) := GroupGain.copies r.ν M

abbrev law (M J : ℕ) := (indexLaw M J).prod ((endsLaw r M).prod (middleLaw r M))

abbrev idx (M J : ℕ) : Records r M J → Index M J := Prod.fst

def seen (M J : ℕ) : Cells (Records r M J) := Dictionary.label (fun x => (x.1,x.2.1))

abbrev Env (J : ℕ) := (r.A × r.A) × Fin J

abbrev envLaw (J : ℕ) := (r.ν.prod r.ν).prod (Cylinder.coin J)

def grouped (M J : ℕ) : Records r M J ≃ GroupGain.Draw (Env r J) r.A M where
  toFun x := (fun i => ((x.2.1 i,(x.1 i).2),(x.1 i).1),x.2.2)
  invFun w := (fun i => ((w.1 i).2,(w.1 i).1.2),fun i => (w.1 i).1.1,w.2)
  left_inv _ := rfl
  right_inv _ := rfl

def series : {m : ℕ} → (Fin m → Piece G) → Piece G
  | 0, _ => Piece.empty G
  | _+1, F => (F 0).join (series (Fin.tail F))

variable (bridge : Bool × Fin J → Piece G)

def triple (x : Bool × Fin J) (z : r.A × r.A) (b : r.A) :=
  (r.piece z.1).join ((bridge x).join ((r.piece b).join (r.piece z.2)))

def word (M : ℕ) (x : Records r M J) :=
  series (fun i => triple r bridge (x.1 i) (x.2.1 i) (x.2.2 i))

theorem word_zero (x : Records r 0 J) : word r bridge 0 x = Piece.empty G := rfl

def rest (x : Records r (M+1) J) : Records r M J :=
  (Fin.tail x.1,Fin.tail x.2.1,Fin.tail x.2.2)

theorem word_step (x : Records r (M+1) J) :
    word r bridge (M+1) x =
      (triple r bridge (x.1 0) (x.2.1 0) (x.2.2 0)).join (word r bridge M (rest r x)) := rfl

end CutOverlaps.History.Gate
