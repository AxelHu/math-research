import CutOverlaps.LayoutCut
import CutOverlaps.ProposalReports

/-! Metric coordinate estimates and individual tests give all
node proposals. The coordinate space may be different on each
report and continuation, with no ambient dimension restriction. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells

universe uX uS

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    [∀ i, IsProbabilityMeasure (ν i)] {ε η K d β : ℝ} {b N : ℕ}
    {e : Ends p ν ε η} {F V : Cells (Path A)}

structure Plot (e : Ends p ν ε η) (b N : ℕ) (F V : Cells (Path A)) (K d β : ℝ) where
  j : ι
  a : Selection e j b N β
  S : Type uS
  [ms : MeasurableSpace S]
  shiftLaw : Measure S
  [prob : IsProbabilityMeasure shiftLaw]
  v : Observations (Path A × S)
  directions : Directions b v
  short : v.H = a.H.read measurable_fst
  trace : Trace (p.law.prod shiftLaw) ((words A b).read measurable_fst) v K d N
  rough : entropy (a.sample.prod shiftLaw) univ v.coarse
    ((F.read measurable_fst).pair ((v.J.pair v.S).pair v.Y)) ≤ K
  flag : Cells (Path A × S)
  binary : flag.parts.card ≤ 2
  pieces : Pieces.{uX,_,_,_} a shiftLaw F V (((v.J.pair v.S).pair v.fine).pair flag)

attribute [instance] Plot.ms Plot.prob

def Plot.trial (t : Plot e b N F V K d β) : OfferTrial e b N F V K d β where
  j := t.j
  a := t.a
  S := t.S
  shiftLaw := t.shiftLaw
  scheme := {
    v := t.v
    directions := t.directions
    short := t.short
    trace := t.trace
    rough := t.rough
    flag := t.flag
    binary := t.binary
    offers := t.pieces.offers }

end CutOverlaps.Grid
