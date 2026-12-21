import CutOverlaps.Offers
import CutOverlaps.SampleReports

/-! The leaf, its decoding and its total information charge are
constructed from one-step proposals. Only the original success
probability enters the increase of the common constant. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells

universe uS

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β K d : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {F V : Cells (Path A)}

structure Scheme (a : Selection e j b N β) (σ : Measure S)
    (F V : Cells (Path A)) (K d : ℝ) where
  v : Observations (Path A × S)
  directions : Directions b v
  short : v.H = a.H.read measurable_fst
  trace : Trace (p.law.prod σ) ((words A b).read measurable_fst) v K d N
  rough : entropy (a.sample.prod σ) univ v.coarse
    ((F.read measurable_fst).pair ((v.J.pair v.S).pair v.Y)) ≤ K
  flag : Cells (Path A × S)
  binary : flag.parts.card ≤ 2
  offers : Offers a σ F V (((v.J.pair v.S).pair v.fine).pair flag)

def Scheme.witness (s : Scheme a σ F V K d) (wf : (words A b).refines F)
    (scale : 48 ≤ β*(1 + 2*(N:ℝ))) : Witness a σ F V (max K (24/β)) d := by
  have h := le_max_left K (24/β)
  refine {
    v := s.v
    directions := s.directions
    short := s.short
    leaf := V.read measurable_fst
    trace := s.trace.grow h
    rough := s.rough.trans h
    resolves := ae_of_all _ (fun _ => ae_of_all _ (fun _ h => h.2))
    tests := ?_ }
  have read : ((s.v.J.pair s.v.S).pair s.v.fine).refines (a.H.read measurable_fst) := by
    rw [←s.short]
    exact ((fst _ _).trans (fst _ _)).trans s.v.includes
  rw [s.short]
  exact (s.offers.entropy wf read s.binary scale).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg zero_le_one (cmi_nonneg _ _ _ _)))

structure OfferTrial (e : Ends p ν ε η) (b N : ℕ) (F V : Cells (Path A)) (K d β : ℝ) where
  j : ι
  a : Selection e j b N β
  S : Type uS
  [ms : MeasurableSpace S]
  shiftLaw : Measure S
  [prob : IsProbabilityMeasure shiftLaw]
  scheme : Scheme a shiftLaw F V K d

attribute [instance] OfferTrial.ms OfferTrial.prob

def OfferTrial.trial (t : OfferTrial e b N F V K d β) (wf : (words A b).refines F)
    (scale : 48 ≤ β*(1 + 2*(N:ℝ))) :
    Trial e b N F V (max K (24/β)) d where
  j := t.j
  β := β
  a := t.a
  S := t.S
  shiftLaw := t.shiftLaw
  witness := t.scheme.witness wf scale

end CutOverlaps.Grid
