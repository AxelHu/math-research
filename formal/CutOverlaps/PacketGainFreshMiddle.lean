import CutOverlaps.PacketGainStagePacket
import CutOverlaps.PacketGainFreshSuffix

/-! The precise coarse information for the intermediate test.
The old label and third ticket are absent when conditioning. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


def Stage.shown {s : ℕ} {C Y Γ : Type} (e : Tickets s × C × Y × Γ) :=
  (e.1.1,e.1.2.1,e.2.1,e.2.2.1)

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


def freshMiddle :
    Probe.Fresh (Q).paths ((W).pair P) γ (tailLaw d marks r Q m) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  exact (Q).cut_fresh
    (exposed := fun a => (U a,shown (E a)))
    (gate := fun a => (E a).2.2.2) (laterPart := fun a => ((E a).1.2.2,R a))
    (recut_law s ((Clock.dialLaw t j).prod ξ) ρ γ (targetLaw law) (Clock.row o m))
    (tailAct d marks r) (tail_meas d marks r m) _ (by
      intro x y same
      exact ⟨congrArg Prod.fst same.symm,congrArg Prod.snd same.symm⟩)

theorem sample_middle (w₀ : Path (Q).A) :
    (freshMiddle ρ γ ξ f g d marks L H J r analytic h law hn hm (t := t) (j := j)).sample w₀ =
      ((E (w₀ 0)).2.2.2,tailAct d marks r (((E (w₀ 0)).1.2.2,R (w₀ 0)),(Q).seed (shift 1 w₀))) :=
  rfl

end Stage
end DistinctPressure.PacketGain
