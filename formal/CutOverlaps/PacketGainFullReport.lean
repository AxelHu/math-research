import CutOverlaps.PacketGainFullTrial

/-! A canonical report on the full product for each fixed
template. It can be read from the high-precision trial, and
its fibers have an explicit uniform diameter. -/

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

def packetLetter (e : R) (x : X) : (Q).A := (e,x)

def productRow (e : Row R k) (b : Row X k) :=
  array O (s.packetLetter r analytic h law hn hm) e b

def reportRow (y : ℝ) (e : Row R k) (b : Row X k) :=
  LongRow.fine (s.productRow r analytic h law hn hm e) ((P^n)^k) y b

theorem report_close (y : ℝ) (e : Row R k) (a b : Row X k)
    (same : s.reportRow r analytic h law hn hm y e a = s.reportRow r analytic h law hn hm y e b)
    (z : unitInterval) :
    dist ((s.productRow r analytic h law hn hm e a).act z)
      ((s.productRow r analytic h law hn hm e b).act z) ≤ tolerance (Scale.resolution y) := by
  have pos : 0 < P := Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  exact fine_close _ (pow_pos (pow_pos pos n) k) (array_card (Scale.support_card _ _) _) same z

def Guarded (κ ζ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  ∀ x : ℝ, n ≤ x →
    let j := ⌈x^2⌉₊
    ∀ a d : Row X j, (∀ i, Scale.part (P^n) x (d i) = Scale.part (P^n) x (a i)) →
      ∀ e : Row D j,
        guardWitness (wordLaw (Iid.weight S.ν (n := m*o.slots)) j)
          (fun u => s.reportRow r analytic h law hn hm ((2+ζ)*x)
            (fun i => s.fill (m := m) r t (e i,u i)))
          (Scale.part (P^n) (2*x)) (κ^(m*o.slots)) a d

end ThreeSegment
end DistinctPressure.PacketGain
