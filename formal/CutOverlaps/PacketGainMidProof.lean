import CutOverlaps.PacketGainMidCost

/-! The middle comparison from an actual prefix location
test, the true gate, and the independent tail law. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles
namespace Stage

variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)


local notation "N" => packet ρ γ ξ f g d marks L H J t j
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.draw N r analytic h law hn hm
local notation "U" => ThreeSegment.target N r analytic h law hn hm
local notation "R" => ThreeSegment.copies N r analytic h law hn hm
local notation "E" => ThreeSegment.extras N r analytic h law hn hm

variable {ε θ : ℝ} {N₀ V R₀ J₀ : ℕ} {C : ℝ} {label : Cells Γ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)
open CutOverlaps.History.Tail

set_option maxHeartbeats 550000 in
theorem middle_of_gate
    (pay : MiddleCost D a n c N₀ V R₀ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (lists : Lists (tailLaw d marks r Q m) N₀ θ a.β)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n)
    (short : ∀ y, (H y).length ≤ R₀*n)
    (good : ∀ i < J₀, Localization.Located (t := t) (j := j)
      ξ d marks L ρ H n i R₀) :
    (N).middleChecks r analytic h law hn hm c J₀ ε := by
  obtain ⟨lists⟩ := lists
  intro i hi
  obtain ⟨order,b,budget,paid⟩ := pay.price i
  obtain ⟨bad,rare,good⟩ := good i hi
  have rate : (2:ℝ)^(1:ℝ) ≤ C := by rw [Real.rpow_one]; exact pay.big
  refine single_middle (t := t) (j := j) (i := i) (c := c) ρ γ ξ f g d marks L H J
    r analytic h law hn hm D a pay.big pay.large short_gate thin pay.bound rich zero_le_one rate
    lists le_rfl order early late cut fixed crossing short pay.small pay.narrow
    paid budget bad rare ?_ ?_
  · exact fun e he y z => (good e he y z).resolve
  exact fun e he y z => (good e he z y).read

end Stage
end DistinctPressure.PacketGain
