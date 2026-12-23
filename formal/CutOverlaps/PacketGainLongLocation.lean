import CutOverlaps.PacketGainLongBall

/-! First expose the initial k letters. The next l letters
are independent of this template. Average the exceptional
sets on the resulting product, then pull back to the path. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


open Localization

variable [Fintype X] {s A b ε p : ℝ} {i m v : ℕ}

theorem locate (E : Extend G s) {C : Charts s}
    (rates : Rates C v j i m ε (Scale.radius A b))
    (thin : ∀ z : Word q.A l, Short (r.row z) (2^C.steps*m) (period v))
    (pos : 0 ≤ p)
    (power : SmallBall (Clock.row q l) (fun z => (r.row z).act 0) (period v) p)
    (paid : (expense C m (Row X k):ℝ) * p ≤ 1/(Fintype.card (Row X k):ℝ)) :
    ∃ bad : Set (Path q.A), MeasurableSet bad ∧
      q.paths.real bad ≤ 1/(Fintype.card (Row X k):ℝ) ∧
      ∀ w ∉ bad, ∀ i m, Localization.Pair (base r put g k w i) (base r put g k w m)
        (after r k l w) j ε (Scale.radius A b) := by
  letI := ThreeSegment.row_prob q k
  letI := ThreeSegment.row_prob q l
  choose M size good using fun v : Word q.A k =>
    sample E rates (array r put (g ∘ v)) r.row thin pos power
  let B : Set (Word q.A k × Word q.A l) := {z | z.2 ∈ M z.1}
  have mb := (Set.toFinite B).measurableSet
  have mp := joint q k l
  have le : ((Clock.row q k).prod (Clock.row q l)).real B ≤ _ :=
    average (fun v => (size v).trans paid)
  exact ⟨_,mp.measurable mb,(mp.measureReal_preimage mb.nullMeasurableSet).le.trans le,
    fun w hw => good _ _ hw⟩

end LongRow
end DistinctPressure.PacketGain
