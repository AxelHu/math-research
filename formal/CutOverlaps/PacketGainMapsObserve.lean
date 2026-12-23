import CutOverlaps.PacketGainMapsRead
import CutOverlaps.PacketGainMapsNear

/-! The actual inverse observation price. Only records already
exposed are used to select a representative's candidate family. -/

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


theorem close_group (x y z : Path (Q).A)
    (hy : y ∈ ((GIVEN).pair P).atPoint x) (hz : z ∈ ((GIVEN).pair P).atPoint x)
    (i : unitInterval) :
    dist (((PIECES x) (CODE y)).act i) (((PIECES x) (CODE z)).act i) ≤ period (c*n) := by
  have ay : front G analytic d.value n c (CODE y) = front G analytic d.value n c (CODE x) := hy.1
  have az : front G analytic d.value n c (CODE z) = front G analytic d.value n c (CODE x) := hz.1
  exact candidate_near d marks L H (PUB (x 0)) analytic (ay.trans az.symm) i

theorem observe_group {v b : ℝ} (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (budget : (2:ℝ)^(((4*n:ℕ):ℝ) * symbolCost G) * period (PacketGain.precision v) < b)
    (x y z : Path (Q).A) (hy : y ∈ (P).atPoint x) (hz : z ∈ (P).atPoint x)
    (known : z ∈ (symbol E).atPoint y) (same : z ∈ ((Q).atScale v).atPoint y) :
    ((DRAW).sample z).1 = ((DRAW).sample y).1 ∧
      dist (Probe.eval ((PIECES x) (CODE y)) J ((DRAW).sample y))
        (Probe.eval ((PIECES x) (CODE z)) J ((DRAW).sample z)) < b := by
  refine ⟨congrArg (fun e : (N).E => e.2.2.2) (show E (z 0) = E (y 0) from known),?_⟩
  apply forecast_distance ρ γ ξ f g d marks L H J r analytic h law hn hm y z
    (PUB (x 0)) hy hz same
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (period_pos _).le) budget
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right ?_
    (generator_cost_nn G))
  exact Nat.cast_le.mpr (fore_length f g d marks _ early late cut fixed)

end Stage
end DistinctPressure.PacketGain
