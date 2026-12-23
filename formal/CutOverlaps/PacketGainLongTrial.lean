import CutOverlaps.PacketGainLongOrigin
import CutOverlaps.PacketGainLongRoll

/-! A finite high-precision comparison, uniformly over the
packet law, the template and the target distribution. -/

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


open Localization
variable [MetricSpace X] [Fintype X] [Nonempty X] {ε θ ζ : ℝ}
    {s δ p C T : ℝ} {N V B v W U : ℕ} {chart : Charts s}
    {label : Cells (Word q.A j)}
    (d : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "J" => (fun v : Word q.A j => r.row v)
local notation "I₀" => Row X k
local notation "Z" => (q.actual (k := k) g u (report r put (R^k) ((2+ζ)*x)))

set_option maxHeartbeats 650000 in
theorem trial (E : Extend G s) (sch : Schedule chart 0 δ p 0 W v U)
    (inv : ∀ a, put (g a) (u a) = a) (tag : q.Sensitive g u)
    (pos : 0 < R) (card : (Fintype.card X:ℝ) ≤ R) (high : R^k ≤ (2:ℝ)^(p*n))
    (long : 0 < n) (hz : 0 < ζ) (wide : (2+2*ζ)*x ≤ Defect.resolution n 0/4)
    (nn : 0 ≤ T) (big : 2 ≤ C) (large : 2*d.maximum ≤ C)
    (sat : Saturated chart T (p*n) (Pressure.bits C) (v*n) k V N x ζ)
    (low : ∀ z : Word q.A l, U*(n:ℝ) ≤ (r.row z).cost)
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period (W*n))} ≤
      (2:ℝ)^(-δ*(↑(W*n:ℕ):ℝ)+2*n))
    (short_gate : ∀ i, ((J) i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist (((J) i).act t) (((J) j).act t) ≤ period N)
    (bound : Budget d a C 1 N V B (Fintype.card I₀))
    (rich : ∀ y : unitInterval, (1-a.η)*N ≤
      entropy (Clock.row q j) univ (scalar N (fun i => radial (deriv ((J) i).wordFun y))) label)
    (lists : ShortTails q.seedLaw Subtype.val N B a.β)
    (short : ∀ w, tolerance T ≤
      (candidate r put g k l w (q.targets u k w)).width) :
    Observes q.paths (words q.A k) Z
      ((q.later k (l+j)).pair (q.atScale ((2+5*ζ)*x))) FX (q.targets u k) ε 6 := by
  have count := array_card card k
  have pc : 0 < C := lt_of_lt_of_le (by norm_num) big
  have rates := row_rates hz sat.two sat.small (pow_pos pos k) count high nn sat.fee sat.tag
  obtain ⟨bad,meas,rare,good⟩ := at_window r put g E sch long wide (count.trans high)
    rates low power
  obtain ⟨b,price,paid⟩ := pay_probe hz sat.two pc.le (pow_bits pc).symm.le
    (count.trans high) sat.read
  obtain ⟨small,narrow⟩ := row_narrow sat.coarse
  obtain ⟨_,left,right,_⟩ := subscale hz sat.two
  have order : V+N ≤ depth ((2+2*ζ)*x) := by
    rw [←Nat.cast_le (α := ℝ),Nat.cast_add]
    exact sat.time.trans ((Scale.resolution_mono (left.trans right)).trans (depth_ge _))
  exact observes r put g u d a inv big large short_gate thin bound rich lists meas rare
    (pow_pos pos _) order short small narrow paid (q.coarse_diameter g u tag k pos card x)
    good price

end LongRow
end DistinctPressure.PacketGain
