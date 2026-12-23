import CutOverlaps.PacketGainMapsObserve

/-! The exceptional set for analytic localization is assessed
with respect to its own marginal, before any code is chosen. -/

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


theorem public_law :
    MeasurePreserving (fun w : Path (Q).A => PUB (w 0)) (Q).paths PUBLAW := by
  letI : MeasurableSpace Tᵤ := ⊤
  letI : MeasurableSingletonClass Tᵤ := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  have mp := (recut_law s ((Clock.dialLaw t j).prod ξ) ρ γ
    (targetLaw law) (Clock.row o m)).comp (Q).head_map
  have fst : MeasurePreserving Prod.fst
      (((targetLaw law).prod PUBLAW).prod (γ.prod ((coin s).prod (Clock.row o m))))
      ((targetLaw law).prod PUBLAW) := ⟨measurable_fst,Measure.fst_prod⟩
  have snd : MeasurePreserving Prod.snd ((targetLaw law).prod PUBLAW) PUBLAW :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact snd.comp (fst.comp mp)

end Stage
end DistinctPressure.PacketGain
