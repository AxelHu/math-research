import CutOverlaps.GateGrowthInput
import CutOverlaps.HistoryMarkerSupport
import CutOverlaps.PairResult
import CutOverlaps.HistoryTailCentre

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

open DistinctPressure DistinctPressure.PacketGain Pressure Pressure.Interval History
open MobiusOverlaps.Cuts
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {J c : ℕ} {η δ ε : ℝ}

open TestGeometry Angles Components
variable {K : Set unitInterval} {m : ℕ} {p : Line.SwapPair G.map}

theorem realize (G : Generators σ) (n : ℕ) (w : Path σ) :
    ∃ P : Piece G, Extends P.act (composeMaps G.map n w) := by
  induction n with
  | zero => exact ⟨Piece.empty G,fun _ => rfl,fun _ _ => differentiableAt_id⟩
  | succ n ih =>
    obtain ⟨P,h⟩ := ih
    let i := w n
    have mem : G.letter i ∈ G.family.system.maps 1 := by
      rw [Markers.first]
      exact G.mem_letters.mpr ⟨i,rfl⟩
    exact ⟨P.join ⟨1,G.letter i,mem⟩,h.compose (G.extends_map i)⟩

theorem realize_pair (p : Line.SwapPair G.map) :
    ∃ L : Bool → Piece G, ∀ b, Extends (L b).act (product G.map (p.word b)) := by
  have h (b : Bool) : ∃ P : Piece G, Extends P.act (product G.map (p.word b)) :=
    realize G _ (MobiusOverlaps.Cuts.extend (p.word b))
  choose L hl using h
  exact ⟨L,hl⟩

theorem log_rep {U : Piece G} {f : ℝ → ℝ} (ext : Extends U.act f) (x : unitInterval) :
    Gate.logD U x = radial (deriv f x) := by
  rw [Gate.logD_slope,Tail.slope_eq ext]
  simp only [radial,Source.loss,CutOverlaps.bits,neg_div,neg_neg]

theorem after_outer {L : Bool → Piece G}
    (hl : ∀ b, Extends (L b).act (product G.map (p.word b))) (A : Piece G)
    (x y : unitInterval) :
    let f := fun u => Gate.logD (A.join (L false)) u - Gate.logD (A.join (L true)) u
    p.lo * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ p.hi * dist x y := by
  obtain ⟨n,w,e⟩ := A.spells
  have outer : Extends A.act (product G.map w) := e.symm ▸ A.extends_word
  have rep (b : Bool) (u : unitInterval) :
      Gate.logD (A.join (L b)) u = radial (deriv (product G.map w ∘ product G.map (p.word b)) u) :=
    by
      have actual := outer.compose (hl b)
      exact log_rep (U := A.join (L b)) actual u
  simp only [rep]
  exact p.bound w x.property y.property

end CutOverlaps.GateGrowth
