import CutOverlaps.PacketGainFreshWord

/-! A deterministic number of independent whole packets can serve as
a derivative gate at each sufficiently large relative scale. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

def Supply (r : Original G q) (b L M W : ℕ) (η : ℝ) : Prop :=
  ∀ N : ℕ, L*b ≤ N → ∃ j : ℕ, j ≤ M*N/b ∧ ∃ label : Cells (Word q.A j),
    (∀ w : Word q.A j, (r.row w).cost ≤ (W:ℝ)*N) ∧
    (∀ w w', w' ∈ label.atPoint w → ∀ y,
      dist ((r.row w).act y) ((r.row w').act y) ≤ period N) ∧
    (∀ y : unitInterval, (1-η)*N ≤ entropy (Clock.row q j) univ
      (Probe.scalar N (fun w => radial (deriv (r.row w).wordFun y))) label)

end CutOverlaps.History.Macro
