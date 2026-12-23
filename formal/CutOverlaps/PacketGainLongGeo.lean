import CutOverlaps.PacketGainLongPass

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


variable [MetricSpace X] {w y z : Path q.A}

theorem close (inv : ∀ a, put (g a) (u a) = a)
    {δ : ℝ} (bound : q.Uniform FX k δ)
    (hy : y ∈ (FH).atPoint w) (hz : z ∈ (FH).atPoint w)
    (t : unitInterval) :
    dist ((candidate r put g k l w (q.targets u k y)).act t)
      ((candidate r put g k l w (q.targets u k z)).act t) ≤ δ := by
  rw [within r put g u hy,within r put g u hz,Subtype.dist_eq,
    product r put g u inv,product r put g u inv]
  have same : z ∈ (FH).atPoint y := by rw [Cells.stable _ hy]; exact hz
  exact q.with_extra bound _ _ same _ t.2

theorem seen (inv : ∀ a, put (g a) (u a) = a)
    {b time : ℝ} (paid : period (PacketGain.precision time) < b)
    (hy : y ∈ (FH).atPoint w) (hz : z ∈ (FH).atPoint w)
    (read : z ∈ ((q.later k (l+j)).pair (q.atScale time)).atPoint y) :
    (q.nextDraw (k+l) j z).1 = (q.nextDraw (k+l) j y).1 ∧
      dist (Probe.eval (candidate r put g k l w (q.targets u k y)) r.row (q.nextDraw (k+l) j y))
        (Probe.eval (candidate r put g k l w (q.targets u k z)) r.row
          (q.nextDraw (k+l) j z)) < b := by
  refine ⟨later_gate q read.1,?_⟩
  rw [within r put g u hy,within r put g u hz,
    forecast r put g u inv,forecast r put g u inv]
  exact (q.seed_close read.2).trans_lt paid

theorem resolve {a A b : ℝ} (pos : 0 < A) (hy : y ∈ (FH).atPoint w) (hz : z ∈ (FH).atPoint w)
    (good : ∀ i m, Localization.Pair (base r put g k w i) (base r put g k w m)
      (after r k l w) j a (Scale.radius A b))
    (near : dist ((candidate r put g k l w (q.targets u k y)).act 0)
      ((candidate r put g k l w (q.targets u k z)).act 0) ≤ period j) :
    z ∈ (q.actual (k := k) g u (report r put A b)).atPoint y := by
  rw [dist_comm] at near
  exact actual_label r put g u hy.1 hz.1 A b
    (fine_eq _ pos ((good (q.targets u k z) (q.targets u k y)).resolve near))

end LongRow
end DistinctPressure.PacketGain
