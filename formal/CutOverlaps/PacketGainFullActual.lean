import CutOverlaps.PacketGainFullReport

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

set_option maxHeartbeats 750000 in
theorem full_checks (ext : Extend G b)
    (sch : Schedule chart 0 ((dimH K).toReal/2) P 0 U₀ v B₀)
    (live : 0 < ε) (small : ε ≤ 1) (hz : 0 < ζ) (long : 0 < L)
    (wide : B₀ ≤ (ε/10)/4*W) (cost : (M:ℝ)*L ≤ (ε/10)/2*W) (pos : 0 < W)
    (size : ∀ x : ℝ, n ≤ x →
      Sized chart d acc v W C₀ N₀ V₀ R₀ L n ⌈x^2⌉₊ x ζ)
    (low : ∀ i, W*(n:ℝ) ≤ ((O).piece i).cost)
    (short : ∀ i, ((O).piece i).length ≤ R₀*n)
    (uniform : History.Tail.Uniform G Q n H₀ C₀ J₀ θ acc.β) (early : H₀ ≤ L)
    (gate : History.Macro.Supply O (W*n) N₀ M V₀ acc.η)
    (guard : s.Guarded r analytic h law hn hm t κ ζ) :
    s.slotChecks r analytic h law hn hm t κ ε ζ := by
  letI := targetMetric G analytic s.d n
  letI := Scale.support_nonempty G.family.system n
  intro x hx
  let put := s.packetLetter r analytic h law hn hm

  obtain ⟨l,bill,seen⟩ := terminal O put T U d acc ext sch
    (by positivity) (by linarith only [small]) hz long wide cost pos
    (fun _ => rfl) ((s.frame r analytic h law hn hm).sensitive analytic)
    (Scale.support_card _ _) (size x hx) low short uniform early gate
  exact ⟨l,bill,C(unitInterval,ℝ),s.reportRow r analytic h law hn hm ((2+ζ)*x),
    guard x hx,seen⟩

end ThreeSegment
end DistinctPressure.PacketGain
