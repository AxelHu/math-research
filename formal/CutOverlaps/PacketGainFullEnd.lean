import CutOverlaps.PacketGainFullSelection

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "D" => s.E × Word t.T m
local notation "F" => Word S.A (m*o.slots)
local notation "R" => s.E × Word o.A m
local notation "X" => Scale.Support G.family.system n


open LongRow Localization Filter Probe
local notation "O" => ThreeSegment.original s r analytic h law hn hm
local notation "P" => (G.family.system.letters.card:ℝ)


variable {ε θ ζ κ b : ℝ} {L B₀ C₀ J₀ U₀ M W N₀ H₀ V₀ R₀ v : ℕ}
    {chart : Charts b}
    (d : Distortion.Data G.map Line.segment) (acc : Accuracy (ε/10) θ)


set_option maxHeartbeats 800000 in
theorem slot_check_of_tests
    (scheme : Scheme G K acc H₀ M W)
    (live : 0 < ε) (small : ε ≤ 1) (hz : 0 < ζ)
    (size : ∀ x : ℝ, n ≤ x →
      Sized scheme.chart d acc scheme.starting W C₀ N₀ V₀
        (LongRow.row_length G W C₀) scheme.scale n ⌈x^2⌉₊ x ζ)
    {α : ℝ} (body : History.Tail.Realization d O n W C₀ α)
    (uniform : History.Tail.Uniform G Q n H₀ C₀ J₀ θ acc.β)
    (gate : History.Macro.Supply O (W*n) N₀ M V₀ acc.η)
    (guard : s.Guarded r analytic h law hn hm t κ ζ) :
    s.slotChecks r analytic h law hn hm t κ ε ζ :=
  full_checks s r analytic h law hn hm t d acc scheme.ext scheme.schedule live small hz
    scheme.order scheme.wide scheme.cost scheme.pos size body.low
    (fun i => length_of_high _ (body.high i)) uniform scheme.early gate guard

end ThreeSegment
end DistinctPressure.PacketGain
