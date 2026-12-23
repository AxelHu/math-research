import CutOverlaps.PacketGainLongFine
import CutOverlaps.PacketGainFreshRows

/-! Build all candidates from the disclosed template.
The sample determines the true candidate even with collisions. -/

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


def array (e : Row D k) (a : Row X k) :=
  r.row (fun i => put (e i) (a i))

def report (A b : ℝ) (e : Row D k) (a : Row X k) :=
  fine (array r put e) A b a

def base (k : ℕ) (w : Path q.A) (a : Row X k) :=
  array r put (g ∘ block 0 k w) a

def after (k l : ℕ) (w : Path q.A) :=
  r.row (block 0 l (shift k w))

def candidate (k l : ℕ) (w : Path q.A) (a : Row X k) :=
  (base r put g k w a).join (after r k l w)

theorem rebuild (inv : ∀ a, put (g a) (u a) = a) (x : Path q.A) :
    base r put g k x (q.targets u k x) = r.row (block 0 k x) := by
  unfold base array
  exact congrArg r.row (funext fun _ => inv _)

variable [MetricSpace X] {w y z : Path q.A}

theorem guards (same : y ∈ (FX).atPoint w) :
    g ∘ block 0 k y = g ∘ block 0 k w := by
  have pair : (g ∘ block 0 k y,Scale.part R x ∘ u ∘ block 0 k y) =
      (g ∘ block 0 k w,Scale.part R x ∘ u ∘ block 0 k w) := same
  exact (Prod.mk.inj pair).1

theorem within (same : y ∈ (FH).atPoint w) (a : Row X k) :
    candidate r put g k l w a = candidate r put g k l y a := by
  have ext : block 0 l (shift k y) = block 0 l (shift k w) := same.2
  have first := guards g u (R := R) (x := x) (k := k) (w := w) (y := y) same.1
  rw [candidate,candidate,base,base,after,after,ext,first]

theorem actual_label (same : y ∈ (FX).atPoint w) (other : z ∈ (FX).atPoint w) (A b : ℝ)
    (h : fine (base r put g k w) A b (q.targets u k z) =
       fine (base r put g k w) A b (q.targets u k y)) :
    z ∈ (q.actual (k := k) g u (report r put A b)).atPoint y := by
  change fine (array r put (g ∘ block 0 k z)) A b (q.targets u k z) =
    fine (array r put (g ∘ block 0 k y)) A b (q.targets u k y)
  rw [guards g u other,guards g u same]
  exact h

end LongRow
end DistinctPressure.PacketGain
