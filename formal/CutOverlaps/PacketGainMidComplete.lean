import CutOverlaps.PacketGainMidPass

/-! The actual middle checks, with no assumptions on
localization, short candidate lists, or random near collisions. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ}

open Phase Probe Decision Angles
namespace Stage
variable {ε θ : ℝ} {L₀ V R₀ N₀ : ℕ} {C : ℝ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)


open CutOverlaps.History.Tail

variable {Γ : Type} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ] [Nonempty Γ]
    {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] {label : Cells Γ} {α : ℝ} {J₀ B₀ : ℕ} (p : Sep D α)
    (γ : Measure Γ) [IsProbabilityMeasure γ] (ξ : Measure I) [IsProbabilityMeasure ξ]
    (f g : σ) (d : Piece G) (marks : Fin s → Piece G) (L : I → Piece G) (J : Γ → Piece G)

local notation "Y" => (p.restart n B₀)
local notation "N" => packet (History.Tail.Draw.ν Y) γ ξ f g d marks L (History.Tail.Draw.piece Y) J t j
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.draw N r analytic h law hn hm
variable {E A B F R : ℕ}

set_option maxHeartbeats 950000 in
theorem actual_middle
    (pay : MiddleCost D a n c N₀ V (restart_length G B₀) C)
    (good : Stopped D p n J₀ B₀)
    (uniform : History.Tail.Uniform G Q n F E R θ a.β)
    (short : ∀ i, (r.piece i).length ≤ A) (copies : m ≤ B*n)
    (budget : 4+B*A ≤ R) (len : F*n ≤ N₀)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n) :
    (N).middleChecks r analytic h law hn hm c J₀ ε := by
  have tails := Uniform.tails d marks r uniform cut fixed short copies budget len
  exact middle_of_gate (t := t) (j := j) (Y).ν γ ξ f g d marks L (Y).piece J
    r analytic h law hn hm D a pay short_gate thin rich tails early late cut fixed crossing
    good.1 (good.2 s t j I ξ d marks L cut fixed crossing)

end Stage
end DistinctPressure.PacketGain
