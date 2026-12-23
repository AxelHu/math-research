import CutOverlaps.HistoryMacroVisible
import CutOverlaps.HistoryGateGain

/-! The derivative estimate, the hidden suffix profile, and the
prescribed row all refer to the same iid sample. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

namespace Cut
variable {r : Original G q} {L : Bool → Piece G} {T : Fin J → Piece G}
    (s : Cut r L T) (p : ℕ)

variable [NeZero J] {η : ℝ}

def visible (M : ℕ) := (s.all p M).visible Prod.fst

theorem near (active : 0 < M)
    (deep : ∀ w : Word q.A p, ((2*N:ℕ):ℝ) ≤ (r.row w).cost)
    (u v : Word q.A (M*width p)) (h : v ∈ (s.visible p M).atPoint u) (y : unitInterval) :
    dist ((r.row u).act y) ((r.row v).act y) ≤ period N := by
  have first (x : s.Outer p) : (N:ℝ) ≤ (s.outer p x).cost := by
    have h := deep x.1
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [outer]
    linarith only [h,cost_nn (s.first x.2),Nat.cast_nonneg (α := ℝ) N,
      Piece.cost_lower (r.row x.1) (s.first x.2)]
  exact (s.all p M).thin Prod.fst (same _ _ _ _ _ active first) u v h y

theorem score (ok : Gate.Precise D M N)
    (gain : Gate.Gain L T M N δ ε η)
    (deep : ∀ w : Word q.A p, ((2*N:ℕ):ℝ) ≤ (r.row w).cost)
    (budget : ∀ y : unitInterval,
      Profile.deficit ((s.innerLaw p).map (fun w => (s.inner p w).act y)) N J δ ≤ ε*N*J)
    (y : unitInterval) :
    (1-η)*N ≤ entropy (Clock.row q (M*width p)) univ
      (Probe.scalar N (fun w => radial (deriv (r.row w).wordFun y))) (s.visible p M) := by
  letI := ThreeSegment.row_prob q p
  let R := fun w : Word q.A p => r.row w
  have first (x : s.Outer p) : ((2*N:ℕ):ℝ) ≤ (s.outer p x).cost :=
    (deep _).trans ((le_add_of_nonneg_right (cost_nn (s.first x.2))).trans
      (Piece.cost_lower _ _))
  have low := gain (s.outerLaw p) (Clock.row q p) (s.innerLaw p)
    (s.outer p) R (s.inner p) budget
  have up := Gate.derivative_entropy (s.outer p) R (s.inner p) L T ok first deep
    (GroupGain.draw (s.envLaw p) (s.innerLaw p) M) y
  have h := le_of_add_le_add_right (low.trans up)
  exact h.trans_eq ((s.all p M).read Prod.fst N y)

end Cut
end CutOverlaps.History.Macro
