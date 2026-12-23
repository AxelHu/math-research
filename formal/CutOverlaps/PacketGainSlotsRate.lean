import CutOverlaps.PacketGainSlotsGuard

/-! Exponential decay in the number of independently filled slots
at each selected guard pays the complete dyadic collision budget.
The number of slots per target letter can be chosen independently
of the old packet, including its length and slot density. -/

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

def slotChecks (κ θ ζ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  let N := (G.family.system.letters.card:ℝ)^n
  ∀ x : ℝ, n ≤ x →
    let j := ⌈x^2⌉₊
    let coarse := (Q).coarseRow T U j N x
    ∃ l : ℕ, (l:ℝ) ≤ θ/10*j ∧ ∃ (Y : Type) (z : Row R j → Row X j → Y),
      (∀ a d : Row X j, (∀ i, Scale.part N x (d i) = Scale.part N x (a i)) →
        ∀ e : Row D j,
          guardWitness (wordLaw (Iid.weight S.ν (n := m*o.slots)) j)
            (fun u => z (fun i => s.fill (m := m) r t (e i,u i)))
            (Scale.part N (2*x)) (κ^(m*o.slots)) a d) ∧
      Probe.Observes (Q).paths (words (Q).A j) ((Q).actual T U z)
        (((Q).later j l).pair ((Q).atScale ((2+5*ζ)*x))) coarse ((Q).targets U j) (θ/10) 6

theorem slot_rows {b : ℕ} {κ θ ζ : ℝ}
    (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (rate : κ^b ≤ ((G.family.system.letters.card:ℝ)^2*8)⁻¹)
    (enough : b*n ≤ m*o.slots)
    (test : s.slotChecks r analytic h law hn hm t κ θ ζ) :
    s.rowChecks r analytic h law hn hm θ ζ := by
  letI := targetMetric G analytic s.d n
  refine ⟨κ^(m*o.slots),pow_nonneg nonneg _,pow_le_one₀ nonneg weak,?_,?_⟩
  · refine (pow_le_pow_of_le_one nonneg weak enough).trans ?_
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) rate _
  intro x large
  obtain ⟨l,short,Y,z,guards,reads⟩ := test x large
  exact ⟨l,short,Y,z,fun a d same => s.all_guards r analytic h law hn hm t z _
    (guards a d same),reads⟩

end ThreeSegment

theorem enough (o : Source K) (b n : ℕ) :
    b*n ≤ o.data.copies b n * o.slots := by
  change _ ≤ o.data.copies b n * o.data.slots
  exact_mod_cast o.data.enough_slots b n

end DistinctPressure.PacketGain
