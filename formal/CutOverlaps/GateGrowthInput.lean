import CutOverlaps.GateGrowthBatch
import CutOverlaps.HistoryShiftMean
import CutOverlaps.HistoryGateAvailable

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

open DistinctPressure DistinctPressure.PacketGain Pressure Pressure.Interval History
open MobiusOverlaps.Cuts
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {J c : ℕ} {η δ ε : ℝ}

def readingAt (L : Bool → Piece G) (T : Fin J → Piece G)
    (a : Piece G × Fin J) (u : unitInterval) :=
  Gate.logD (a.1.join (L false)) ((T a.2).act u) -
    Gate.logD (a.1.join (L true)) ((T a.2).act u)

def Ready (G : Generators σ) (c : ℕ) :=
  ∀ J : ℕ, ∃ (L : Bool → Piece G) (T : Fin J → Piece G),
    Shift.Controlled (readingAt L T) c

theorem available (ready : Ready G c) : Gate.Available G := by
  intro δ η hd p
  obtain ⟨F,wide⟩ := exists_nat_gt (max 3 (2*Shift.fee c) / (δ/4))
  have a := (div_lt_iff₀' (by positivity : 0 < δ/4)).mp wide
  have large := (le_max_left _ _).trans_lt a
  have room := (le_max_right _ _).trans_lt a
  have live : 0 < F := by
    by_contra! h
    rw [show F=0 by omega,Nat.cast_zero,mul_zero] at large
    norm_num at large
  obtain ⟨ε,pe,n,pn,out⟩ := lower hd p live large.le
  refine ⟨ε,pe,n,pn,?_⟩
  filter_upwards [eventually_gt_atTop 0] with J pj
  letI : NeZero J := ⟨pj.ne'⟩
  obtain ⟨L,T,ctrl⟩ := ready J
  refine ⟨L,T,?_⟩
  filter_upwards [out J,Gate.absorb p] with N good cost
  apply Gate.gain_of_half L T cost
  intro X Y W _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ τ _ A R B ok
  let f (y : Y) (w : W) := (B w).act ((R y).act 0)
  let g (s : X × Fin J) := readingAt L T (A s.1,s.2)
  have controlled : Shift.Controlled g c := fun x j => ctrl (A x) j
  exact good (Shift.env μ ν J) τ (Gate.signal A R B L T)
    (Shift.mean μ ν τ _ f g controlled (Gate.signal_diff A R B L T)
      (fun y => ok _) hd pe.le live room.le)

end CutOverlaps.GateGrowth
