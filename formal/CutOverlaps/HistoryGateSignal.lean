import CutOverlaps.HistoryGateGroup
import CutOverlaps.PacketGainFreshWord

/-! The common logarithmic derivative observable for the two uses of
the gate. The selector difference is false minus true. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Angles
variable {X Y W : Type} (A : X → Piece G) (R : Y → Piece G) (B : W → Piece G)
    (L : Bool → Piece G) (T : Fin J → Piece G)

abbrev MultiEnv (X Y : Type) (J : ℕ) := (X × Y) × Fin J

def logD (P : Piece G) (x : unitInterval) : ℝ := radial (deriv P.wordFun x)

theorem logD_slope (P : Piece G) (x : unitInterval) : logD P x = -slope P x := by
  rw [slope_eq P.extends_word]
  simp only [logD,radial,Source.loss,CutOverlaps.bits,neg_div,neg_neg]

theorem logD_join (P Q : Piece G) (x : unitInterval) :
    logD (P.join Q) x = logD P (Q.act x) + logD Q x := by
  simp only [logD_slope,slope_join,neg_add]

def signal (s : MultiEnv X Y J) (i : Bool) (w : W) :=
  logD ((A s.1.1).join ((L i).join ((T s.2).join (B w)))) ((R s.1.2).act 0)

theorem signal_diff (x : X) (y : Y) (j : Fin J) (w : W) :
    signal A R B L T ((x,y),j) false w - signal A R B L T ((x,y),j) true w =
      radial (deriv ((A x).join (L false)).wordFun ((T j).act ((B w).act ((R y).act 0)))) -
      radial (deriv ((A x).join (L true)).wordFun ((T j).act ((B w).act ((R y).act 0)))) := by
  change _ = logD ((A x).join (L false)) _ - logD ((A x).join (L true)) _
  simp only [signal,logD_join,Piece.join_act]
  ring

def summand (s : MultiEnv X Y J × Bool) (w : W) :=
  (A s.1.1.1).join (((L s.2).join (T s.1.2)).join ((B w).join (R s.1.1.2)))

def composite (M : ℕ) (u : GroupGain.Draw (MultiEnv X Y J) W M) :=
  series (fun i => summand A R B L T (u.1 i) (u.2 i))

theorem specialize (r : Tail.Draw G) (M : ℕ) (u : Records r M J) :
    composite r.piece r.piece r.piece L T M (grouped r M J u) =
      word r (fun z => (L z.1).join (T z.2)) M u := rfl

end CutOverlaps.History.Gate
