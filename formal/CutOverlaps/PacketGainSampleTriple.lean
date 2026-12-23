import CutOverlaps.PacketGainSampleLift

/-! Splitting off the true two-coordinate dial from the three-part
record preserves every marker, gate, link and word. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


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
local notation "A₀" => (fun z : Z => Clock.dial G f g t j (Prod.fst (Prod.fst z)))
local notation "L₀" => (fun z : Z => L (Prod.snd (Prod.fst z)))
local notation "M₀" => (middle (C := Clock.Dial t j × I) H J)
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.draw N r analytic h law hn hm
local notation "R" => ThreeSegment.original N r analytic h law hn hm

def triple_draw (t j : ℕ) : Clock.Draw (ThreeSegment.original
    (packet ρ γ ξ f g d marks L H J t j) r analytic h law hn hm) f g t j := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  let S := packet ρ γ ξ f g d marks L H J t j
  let rewire := fun (z : Clock.Dial t j) (x : Tickets s × I × Y × Γ) =>
    (x.1,(z,x.2.1),x.2.2)
  exact {
    X := ((Tickets s × I × Y × Γ) × Word o.A m) × Scale.Support G.family.system n
    μ := (((ticket s).prod (ξ.prod (ρ.prod γ))).prod (Clock.row o m)).prod (targetLaw law)
    rest := fun x =>
      let bridge := S.bridge (rewire (0,0) x.1.1)
      let old := (r.row x.1.2).join d
      let first := (d.join (marks x.1.1.1.1))
      first.join ((Piece.mk n x.2).join (d.join (bridge.join old)))
    build := fun z x => ((rewire z x.1.1,x.1.2),x.2)
    action := fun _ _ _ => rfl
    law := ((((Extract.first (Clock.dialLaw t j) ξ).left (ρ.prod γ)).right (ticket s)).left
      (Clock.row o m)).left (targetLaw law) }

end Stage
end DistinctPressure.PacketGain
