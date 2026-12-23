import CutOverlaps.HistoryGateProtocol
import CutOverlaps.HistoryGateAvailable
import CutOverlaps.HistoryTailAlphabet
import CutOverlaps.PacketGainMidComplete
import CutOverlaps.PacketGainFullEnd

/-! All length-independent choices used by the two simultaneous gates.
Here ε is the error charged to a reused row and θ is the list exponent. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

def relax {θ : ℝ} (a : Probe.Accuracy (ε/10) θ) (pos : 0 < ε) (small : ε ≤ 1) :
    Probe.Accuracy ε θ where
  β := a.β
  α := a.α
  κ := a.κ
  η := a.η
  loss r h := { a.loss r h with
    rate := (a.loss r h).rate.trans (by linarith only [pos])
    bound := small }
  positive := a.positive
  room := a.room
  margin := a.margin
  entropy := a.entropy
  share := a.share

structure Plan (D : Distortion.Data G.map Line.segment) (K : Set unitInterval)
    (A B J₀ : ℕ) (ε : ℝ) where
  pos : 0 < ε
  small : ε ≤ 1
  θ : ℝ
  acc : Probe.Accuracy (ε/10) θ
  B₀ : ℕ
  H : ℕ
  L₀ : ℕ
  M : ℕ
  J : ℕ
  [jpos : NeZero J]
  F : ℕ
  R : ℕ
  E : ℕ
  C : ℕ
  b₀ : ℕ
  δ : ℝ
  err : ℝ
  a : ℝ
  p : Sep D a
  L : Bool → Piece G
  T : Fin J → Piece G
  scheme : LongRow.Scheme G K acc H (10*M) (size B₀ M L₀)
  live : 0 < δ
  good : 0 < err
  active : 0 < M
  long : 0 < L₀
  large : H ≤ L₀
  cap : (G.family.system.letters.card:ℝ) ≤ acc.κ*L₀
  first : 9 ≤ R
  last : 4+B*A ≤ R
  outer : Exterior G R E
  bound : 2*E+2 ≤ C
  paid : C ≤ size B₀ M L₀
  rate : 12*C*δ ≤ err * size B₀ M L₀
  deep : 1 ≤ F
  wide : 4*δ ≤ err*F
  nn : 0 ≤ a
  slack : ((dimH K).toReal-a)*size B₀ M L₀ ≤ ε
  stopped : ∀ᶠ n in atTop, Stage.Stopped D p n J₀ B₀
  prepared : ∀ᶠ n in atTop, Prepared p L T B₀ L₀ M n δ err acc.η b₀
  lists : ∀ᶠ n in atTop, ∀ {q : Source K} (o : Original G q),
    Realization D o n (size B₀ M L₀) C a → Uniform G q n H C R θ acc.β

attribute [instance] Plan.jpos

variable (u : Plan D K A B J₀ ε)

abbrev Plan.width := size u.B₀ u.M u.L₀
abbrev Plan.gateWidth := 6*u.M*u.L₀
abbrev Plan.firstScale := Stage.front_price G (Stage.restart_length G u.B₀)
  (u.gateWidth+1) u.L₀

end CutOverlaps.History.Trial
