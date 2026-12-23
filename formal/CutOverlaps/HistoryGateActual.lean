import CutOverlaps.HistoryGateTransport
import CutOverlaps.HistoryGateBatch

/-! Realization of the small gate. Every constant in the cost estimate
is fixed before the base scale n is chosen. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)


open Probe Angles

variable (L : Bool → Piece G) (T : Fin J → Piece G)

def link (s : Bool × Fin J) := (L s.1).join (T s.2)

theorem actual [NeZero J] (ok : Precise D M n)
    (deep : ∀ i, ((2*n:ℕ):ℝ) ≤ (r.piece i).cost)
    (y : unitInterval) :
    entropy (GroupGain.draw (envLaw r J) r.ν M) univ
        (GroupGain.level (signal r.piece r.piece r.piece L T) M n)
        (Dictionary.label Prod.fst) ≤
    entropy (law r M J) univ (scalar n (fun u =>
        radial (deriv (word r (link L T) M u).wordFun y))) (seen r M J) + GroupGain.loss 7 := by
  have h := derivative_entropy r.piece r.piece r.piece L T ok deep deep
    (GroupGain.draw (envLaw r J) r.ν M) y
  rw [← grouped_entropy r M J (scalar _ _)] at h
  exact h

variable (p : Sep D a) {L₀ : ℕ}

def overhead (p : Sep D a) (L₀ M : ℕ) (b : ℝ) :=
  toll D + (M*(3*(((2*L₀:ℕ):ℝ)*(p.extra+toll D)+toll D)+b+toll D)+toll D)

theorem restarted [NeZero J] (pos : 0 ≤ a)
    (size : ∀ s, Tail.charge D (link L T s) ≤ b) (n L₀ M : ℕ) :
    Batch D n (6*M*L₀) a (overhead p L₀ M b)
      (law (p.restart n (2*L₀)) M J) (word (p.restart n (2*L₀)) (link L T) M) := by
  have h := batch _ (link L T) (p.batch pos n (2*L₀)) size M
  rw [show M*(3*(2*L₀)) = 6*M*L₀ by ring] at h
  exact h

theorem conditional [NeZero J] (pos : 0 ≤ a) (n L₀ M : ℕ) :
    a*((6*M*L₀:ℕ)*n:ℝ) ≤ entropy (law (p.restart n (2*L₀)) M J) univ
      (Dictionary.label id) (Dictionary.label (idx (p.restart n (2*L₀)) M J)) := by
  rw [price]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.restart_info pos n (2*L₀))
    (show 0 ≤ 3*(M:ℝ) by positivity))
  push_cast
  exact le_of_eq (by ring)

end CutOverlaps.History.Gate
