import CutOverlaps.PacketGainLongGeo

/-! The first k packets can have arbitrary product collisions.
Only the disclosed template and the k targets are used when a
candidate row is reconstructed. -/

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


variable [MetricSpace X] [Fintype X] [Nonempty X] {ε θ : ℝ}
    {A y time C b ω δ : ℝ} {N V B hi : ℕ} {E : Set (Path q.A)}
    {label : Cells (Word q.A j)}
    (d : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "CW" => (words q.A k)
local notation "H" => (q.later k l)
local notation "J" => (fun v : Word q.A j => r.row v)
local notation "O" => (Cells.pair (q.later k (l+j)) (q.atScale time))
local notation "I₀" => Row X k
local notation "U" => (q.targets u k)
local notation "Z" => (q.actual (k := k) g u (report r put A y))

set_option maxHeartbeats 550000 in
theorem observes
    (inv : ∀ a, put (g a) (u a) = a)
    (big : 2 ≤ C) (large : 2*d.maximum ≤ C)
    (short_gate : ∀ i, ((J) i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist (((J) i).act t) (((J) j).act t) ≤ period N)
    (bound : Budget d a C 1 N V B (Fintype.card I₀))
    (rich : ∀ y : unitInterval, (1-a.η)*N ≤
      entropy (Clock.row q j) univ (scalar N (fun i => radial (deriv ((J) i).wordFun y))) label)
    (lists : ShortTails q.seedLaw Subtype.val N B a.β)
    (marked : MeasurableSet E) (rare : q.paths.real E ≤ 1/(Fintype.card I₀:ℝ))

    (pos : 0 < A) (order : V+N ≤ hi)
    (short : ∀ w, ω ≤ (candidate r put g k l w (U w)).width)
    (small : 4*δ ≤ ω) (narrow : δ ≤ ω*period (V+N))
    (paid : (2*Fintype.card I₀)*C*b ≤ ω*period hi*period N)
    (diam : q.Uniform FX k δ)
    (good : ∀ w ∉ E, ∀ i m, Localization.Pair (base r put g k w i) (base r put g k w m)
      (after r k l w) hi (ω*mesh I₀ hi) (Scale.radius A y))
    (budget : period (PacketGain.precision time) < b) :
    Observes q.paths CW Z O FX U ε 6 := by
  letI := ThreeSegment.row_prob q j
  have rate : (2:ℝ)^(1:ℝ) ≤ C := by rw [Real.rpow_one]; exact big
  let sample := q.row_fresh j ((CW).pair H) (Chunk.split k l)
  have known : (O).refines H := ((q.later k (l+j)).fst (q.atScale time)).trans (later_read q k l j)
  refine from_maps d a J big large short_gate thin bound rich sample zero_le_one rate lists
    (q.targets_known u k) (q.coarse_known g u k R x) known marked rare (candidate r put g k l)
    le_rfl order short small narrow paid ?_ ?_ ?_ ?_
  · exact fun _ _ _ hy _ hz => close r put g u inv diam hy hz
  · exact fun w hw _ hy _ hz => resolve r put g u pos hy hz (good w hw)
  · exact fun w hw y _ z _ => (good w hw (U z) (U y)).read
  exact fun _ _ _ hy _ hz => seen (j := j) r put g u inv budget hy hz

end LongRow
end DistinctPressure.PacketGain
