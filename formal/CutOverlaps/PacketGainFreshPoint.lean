import CutOverlaps.PacketGainFreshMiddle
import CutOverlaps.PacketGainFreshWord

/-! The middle test compares a candidate at one real continuation.
The common outer map and the link to the gate are already known
from the reduced packet label. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


theorem Original.point {q : Source K} (r : Original G q) (w : Path q.A) :
    q.seed w = (r.piece (w 0)).act (q.seed (shift 1 w)) := by
  apply Subtype.ext
  exact (q.seed_row w 1).trans (r.action (w 0) _)

namespace Stage
abbrev Shown (s t j : ℕ) (I Y : Type) :=
  Fin s × Fin s × (Clock.Dial t j × I) × Y

def fore {s t j : ℕ} {I Y : Type} (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (e : Shown s t j I Y) :=
  ((Clock.dial G f g t j e.2.2.1.1).join d).join (marks e.1)

def link {s t j : ℕ} {I Y : Type} (d : Piece G) (marks : Fin s → Piece G)
    (L : I → Piece G) (H : Y → Piece G) (e : Shown s t j I Y) :=
  (L e.2.2.1.2).join (d.join ((marks e.2.1).join (H e.2.2.2)))

def candidate {s t j : ℕ} {I Y : Type} (d : Piece G) (marks : Fin s → Piece G)
    (L : I → Piece G) (H : Y → Piece G) (e : Shown s t j I Y)
    (u : Scale.Support G.family.system n) :=
  ((Piece.mk n u).join d).join (link d marks L H e)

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

theorem point_middle (x : Path (Q).A) :
    let e := PUB (x 0)
    let a := (DRAW).sample x
    (Q).seed x = (fore f g d marks e).act
      ((candidate d marks L H e (U (x 0))).act ((J a.1).act a.2)) := by
  exact ((N).original r analytic h law hn hm).point x

theorem forecast_middle (x : Path (Q).A) :
    let e := PUB (x 0)
    let a := (DRAW).sample x
    let u := candidate d marks L H e (U (x 0))
    (Q).output x = (fore f g d marks e).wordFun (u.wordFun ((J a.1).wordFun a.2)) := by
  intro e a u
  rw [(J a.1).word_eq,u.word_eq,(fore f g d marks e).word_eq]
  exact congrArg Subtype.val (point_middle ρ γ ξ f g d marks L H J r analytic h law hn hm x)

end Stage
end DistinctPressure.PacketGain
