import CutOverlaps.ClockPacketTail
import CutOverlaps.PacketGainSource
import CutOverlaps.PhaseWindows

/-! The two tests on a packet alphabet. The report may be any
function on the actual records. Its accuracy is measured uniformly
on the original interval, including endpoints. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {E V : Type} {l : ℕ}

abbrev row (l : ℕ) := marginal (Line.bernoulli q.ν) l

def forward (F : q.A → ℕ) (t : ℕ) : Prop :=
  ∀ a b, F a = F b → ∀ x ∈ Line.segment, dist (q.f a x) (q.f b x) ≤ Phase.period t

def report (R : Word q.A l → E) (t : ℕ) : Prop :=
  ∀ a b, R a = R b → ∀ x ∈ Line.segment,
    dist (product q.f a x) (product q.f b x) ≤ Phase.period t

def loss (L : q.A → V) (R : Word q.A l → E) (i : Fin l) : ℝ :=
  entropy (row q l) univ (label (fun w => L (w i)))
    (label (fun w => (R w,tail i w)))

def FromRight (L : q.A → V) (R : Word q.A l → E) (budget : ℝ) : Prop :=
  ∑ i : Fin l, loss q id R i ≤
    l * (price q.ν id - price q.ν L) + budget

def FromLeft (L : q.A → V) (v : ℕ) : ℝ :=
  entropy q.paths univ (symbol L) (location q.model v)

def LowCost (L : q.A → V) (t : ℕ) (budget : ℝ) : Prop :=
  ∃ F : q.A → ℕ, forward q F t ∧ entropy q.paths univ (symbol F) (symbol L) ≤ budget

end DistinctPressure.PacketGain.Clock
