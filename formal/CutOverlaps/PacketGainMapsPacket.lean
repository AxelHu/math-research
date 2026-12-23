import CutOverlaps.PacketGainMapsPublic
import CutOverlaps.PacketGainMapsMiddle

/-! Intermediate information in the actual independent packet,
using only finite gate, tail and localization estimates. -/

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
local notation "W" => (symbol U)
local notation "P" => (symbol (shown ∘ E))

local notation "DRAW" => freshMiddle ρ γ ξ f g d marks L H J r analytic h law hn hm
    (t := t) (j := j)
local notation "PUB" => (shown ∘ E)


local notation "Tᵤ" => Scale.Support G.family.system n
local notation "GIVEN" => (symbol (front G analytic (Piece.value d) n c ∘ U))
local notation "CODE" => (fun w₁ : Path (Source.A Q) => U (w₁ 0))
local notation "PIECES" => (fun w₁ : Path (Source.A Q) =>
  candidate d marks L H (PUB (w₁ 0)))

local notation "OUT" => Shown s t j I Y
local notation "PUBLAW" => Measure.prod (coin s)
  (Measure.prod (coin s) (Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) ρ))


variable {ε θ : ℝ} {lo hi N₀ V B₀ R₀ i : ℕ} {C L₀ b : ℝ} {label : Cells Γ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)
local notation "CUT" => (Defect.resolution n i)
local notation "OLD" => (symbol (oldTag o (Subtype.val (Piece.value d)) n c ∘ R))
local notation "SCALE" => tolerance (Nat.cast ((5+R₀)*n:ℕ) * symbolCost G)
local notation "GUESS" => candidate d marks L H

set_option maxHeartbeats 450000 in
theorem single_middle
    (big : 2 ≤ C) (large : 2*D.maximum ≤ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (bound : Budget D a C L₀ N₀ V B₀ (Fintype.card Tᵤ))
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (live : 0 ≤ L₀) (rate : (2:ℝ)^L₀ ≤ C)
    (lists : ShortTails (tailLaw d marks r Q m) Subtype.val N₀ B₀ a.β)
    (start : V+N₀ ≤ lo) (order : lo ≤ hi)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n)
    (short : ∀ y, (H y).length ≤ R₀*n)
    (small : 4*period (c*n) ≤ SCALE) (narrow : period (c*n) ≤ SCALE*period lo)
    (paid : (2*Fintype.card Tᵤ)*C*b ≤ SCALE*period hi*period N₀)
    (budget : (2:ℝ)^(((4*n:ℕ):ℝ) * symbolCost G) *
      period (PacketGain.precision (CUT/2)) < b)
    (bad : Set OUT) (rare : (PUBLAW).real bad ≤ 1/(Fintype.card Tᵤ:ℝ))
    (res : ∀ e ∉ bad, ∀ y z : Tᵤ,
      dist ((GUESS e y).act 0) ((GUESS e z).act 0) ≤ period hi →
      ∀ t : unitInterval, dist (evaluate y.val (d.act t)) (evaluate z.val (d.act t)) ≤
        Scale.radius ((G.family.system.letters.card:ℝ)^n) (CUT/8))
    (localize : ∀ e ∉ bad, ∀ y z : Tᵤ, SCALE * mesh Tᵤ hi ≤
      dist ((GUESS e z).act 0) ((GUESS e y).act 0) →
      Localized (GUESS e z).wordFun (GUESS e y).wordFun L₀) :
    letI := targetMetric G analytic d.value n
    Middle Q U GIVEN (symbol E) OLD ε i := by
  letI := targetMetric G analytic d.value n
  have right := reads_public ρ γ ξ f g d marks L H J r analytic h law hn hm GIVEN OLD (CUT/2)
  have mp := public_law ρ γ ξ f g d marks L H J r analytic h law hn hm (t := t) (j := j)
  have meas : MeasurableSet bad := (Set.toFinite _).measurableSet
  refine Source.middle_geometry D a J Q analytic d U (symbol E) OLD P
    big large short_gate thin bound rich DRAW live rate lists right (mp.measurable meas)
    ((mp.measureReal_preimage meas.nullMeasurableSet).le.trans rare)
    PIECES start order ?_ small narrow paid ?_ ?_ ?_ ?_
  · exact fun _ => candidate_width d marks L H _ cut fixed crossing short _
  · exact fun x y hy z hz => close_group (c := c) (t := t) (j := j) ρ γ ξ f g d marks L H J r analytic h law hn hm x y z hy hz
  · exact fun x good => res (PUB (x 0)) good
  · exact fun x good => localize (PUB (x 0)) good
  · exact fun x y hy z hz => observe_group (t := t) (j := j) ρ γ ξ f g d marks L H J r analytic h law hn hm
      early late cut fixed budget x y z hy hz

end Stage
end DistinctPressure.PacketGain
