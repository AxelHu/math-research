import CutOverlaps.PacketGainSlotsRate

/-! The slot experiment no longer assumes its own closure under
reuse. There are no restrictions on the old law beyond its ordered
independent slots and its representation by original products. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Clock

namespace SlotLaw

variable (S : SlotLaw G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))
    {b : ℕ} {κ : ℝ}

def Trials (κ : ℝ) (b : ℕ) (hb : 0 < (b:ℝ)) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ (o : Source K) (r : Original G o) (t : Template S o r),
    ∀ J : ℕ, 0 < J → ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∃ d : ℕ → Piece G, ∀ c ≥ N₀,
    ∀ (j : ℕ → ℕ) (hj : ∀ i, 0 < j i), StrictMono j →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ (A C : ℝ) (s : ℕ → ThreeSegment G),
      let N := j ∘ ρ
      let hn := fun i => hj (ρ i)
      let hm := fun i => copies_positive o hb (hn i)
      let q := fun i => (s i).draw r analytic h (valid (N i)) (hn i) (hm i)
      let L := fun i => (s i).packetLabel r analytic h (valid (N i)) (hn i) (hm i) c
      RowChecks q N L θ τ ∧
      (∀ᶠ i in atTop, (s i).suffix = d (N i) ∧ (s i).Linear (N i) A ∧
        (∃ width η : ℝ, (s i).Priced (N i) θ width C ∧
          η*width ≤ θ*N i ∧ ((dimH K).toReal-η)*width ≤ Dictionary.price (s i).ν id) ∧
        (s i).middleChecks r analytic h (valid (N i)) (hn i) (hm i) c J θ ∧
        (s i).slotChecks r analytic h (valid (N i)) (hn i) (hm i) t κ θ ζ)

theorem triples (hb : 0 < (b:ℝ)) (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (rate : κ^b ≤ ((G.family.system.letters.card:ℝ)^2*8)⁻¹)
    (tests : S.Trials analytic h valid κ b hb) :
    Triples G analytic h valid S.Admits b hb := by
  intro θ pos small o r adm J large ζ hz tiny τ ht
  obtain ⟨t⟩ := adm
  obtain ⟨start,d,experiments⟩ := tests θ pos small o r t J large ζ hz tiny τ ht
  refine ⟨start,d,?_⟩
  intro c room j hj mono
  obtain ⟨ρ,increasing,A,C,s,rows,all⟩ := experiments c room j hj mono
  refine ⟨ρ,increasing,A,C,s,rows,?_⟩
  filter_upwards [all] with i data
  let n := j (ρ i)
  let hn := hj (ρ i)
  let hm := copies_positive o hb hn
  obtain ⟨suffix,linear,price,middle,slots⟩ := data
  exact ⟨suffix,linear,price,middle,
    (s i).slot_rows r analytic h (valid n) hn hm t nonneg weak rate (enough o b n) slots,
    ⟨(s i).retained r analytic h (valid n) hn hm t⟩⟩

end SlotLaw
end DistinctPressure.PacketGain
