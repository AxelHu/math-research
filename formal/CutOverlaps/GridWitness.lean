import CutOverlaps.SampleTests
import CutOverlaps.GridDirections
import CutOverlaps.GridTree

/-! The lifted certificate now uses the original process, a future
law, the selected words and the independent translate. Domination,
marginals and independence are conclusions of the construction. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β K d : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {F V : Cells (Path A)}

structure Witness (a : Selection e j b N β) (σ : Measure S)
    (F V : Cells (Path A)) (K d : ℝ) where
  v : Observations (Path A × S)
  directions : Directions b v
  short : v.H = a.H.read measurable_fst
  leaf : Cells (Path A × S)
  trace : Trace (p.law.prod σ) ((words A b).read measurable_fst) v K d N
  rough : entropy (a.sample.prod σ) univ v.coarse
    ((F.read measurable_fst).pair ((v.J.pair v.S).pair v.Y)) ≤ K
  resolves : ∀ᵐ x ∂a.sample.prod σ, ∀ᵐ y ∂a.sample.prod σ,
    y ∈ (((F.read measurable_fst).pair v.H).pair leaf).atPoint x →
      y ∈ (V.read measurable_fst).atPoint x
  tests : entropy (a.sample.prod σ) univ leaf ((F.read measurable_fst).pair v.H) ≤
    K * (1 + cmi (a.sample.prod σ) ((words A b).read measurable_fst)
      ((v.J.pair v.S).pair v.fine) (F.read measurable_fst))

def Trace.grow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Cells Ω} {v : Observations Ω} {L : ℝ}
    (t : Trace μ W v K d N) (h : K ≤ L) : Trace μ W v L d N :=
  { t with
    size := t.size.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    errors := t.errors.trans h }

def Witness.certificate (w : Witness a σ F V K d) :
    Certificate p (ProbabilityTheory.cond p.law (e.rejected j b N)ᶜ) b F V
      (max K (4*e.D)) d N := by
  have low : 4 ≤ max K (4*e.D) :=
    le_trans (by linarith only [e.large] : 4 ≤ 4*e.D) (le_max_right _ _)
  have high := le_max_right K (4*e.D)
  have h4 : 0 ≤ 4*e.D := by linarith only [e.large]
  let H := le_max_left K (4*e.D)
  refine {
    Ω := Path A × S
    actual := p.law.prod σ
    reference := (experiment p b (ν j)).prod σ
    sample := a.sample.prod σ
    path := Prod.fst
    law := fst_law σ _
    retained := ?_
    analysis := {
      v := w.v
      leaf := w.leaf
      trace := w.trace.grow H
      reference := ?_
      actual := ?_
      future := w.directions.future
      past := w.directions.past
      rough := w.rough.trans H
      resolves := w.resolves
      tests := ?_ } }
  · intro x
    rw [(fst_law σ a.sample).map_eq]
    exact (a.retained x).trans (mul_le_mul_of_nonneg_right low measureReal_nonneg)
  · intro E hE
    exact (dominated_product σ (by norm_num) a.by_reference E hE).trans
      (mul_le_mul_of_nonneg_right low measureReal_nonneg)
  · intro E hE
    exact (dominated_product σ h4 a.by_actual E hE).trans
      (mul_le_mul_of_nonneg_right high measureReal_nonneg)
  exact w.tests.trans (mul_le_mul_of_nonneg_right H
    (add_nonneg zero_le_one (cmi_nonneg _ _ _ _)))

end CutOverlaps.Grid
