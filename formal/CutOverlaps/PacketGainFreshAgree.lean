import CutOverlaps.PacketGainFreshDistance
import CutOverlaps.PacketGainFreshGate

/-! The reduced public label suffices for the algebraic prediction.
The larger observed label gives the exact gate record. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe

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


def prediction (e : Shown s t j I Y) (u : Scale.Support G.family.system n)
    (a : Γ × unitInterval) :=
  (candidate d marks L H e u).wordFun ((J a.1).wordFun a.2)

theorem forecast_distance (x y : Path (Q).A) (e : Shown s t j I Y)
    (hx : PUB (x 0) = e) (hy : PUB (y 0) = e)
    {v b : ℝ} (same : y ∈ ((Q).atScale v).atPoint x)
    (budget : (2:ℝ)^((fore f g d marks e).length * symbolCost G) *
      period (PacketGain.precision v) < b) :
    dist (prediction d marks L H J e (U (x 0)) ((DRAW).sample x))
      (prediction d marks L H J e (U (y 0)) ((DRAW).sample y)) < b := by
  let guess (w₀ : Path (Q).A) := (candidate d marks L H e (U (w₀ 0))).act
    ((J ((DRAW).sample w₀).1).act ((DRAW).sample w₀).2)
  have point (w₀ : Path (Q).A) (known : PUB (w₀ 0) = e) :
      (Q).seed w₀ = (fore f g d marks e).act (guess w₀) := by
    unfold guess
    rw [← known]
    exact point_middle ρ γ ξ f g d marks L H J r analytic h law hn hm w₀
  have close := (Q).seed_close same
  rw [point x hx,point y hy] at close
  have cmp := Piece.seen close budget
  unfold prediction
  rw [Piece.word_eq,Piece.word_eq,Piece.word_eq,Piece.word_eq]
  exact cmp

theorem reads_public (B D : Cells (Path (Q).A)) (v : ℝ) :
    ((base B (symbol E) D).pair ((Q).atScale v)).refines P := by
  intro x y same
  exact congrArg shown (show E (y 0) = E (x 0) from same.1.2.1)

end Stage
end DistinctPressure.PacketGain
