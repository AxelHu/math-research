import CutOverlaps.PairCurveClosing
import CutOverlaps.PairCurveRealize
import CutOverlaps.HistorySourceFormula

/-! In the normalized coordinate the one-dimensional formula
now holds for the original alphabet, with no angular, graph,
or first-return condition on the user-supplied data. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Curve.Model
open Components Geometric Angles

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

include m in
theorem source (p : Process A) (hp : p.Positive) : History.SourceConclusion Ω f p 1 := by
  obtain ⟨K,compact,conn,sub,hull,large⟩ := m.blocks
  have zero : (0:ℂ) ∈ interior K := hull m.ref (subset_closure ⟨0,m.center,m.fixes⟩)
  obtain ⟨L,pos,r,core,outer,_,angles⟩ := large.exists
  have positive := p.positive_blocks hp L
  exact History.source_formula m.family compact sub ⟨_,zero⟩ pos r p 1
    ((m.blocked pos).formula r core outer conn.isPreconnected zero
      (p.blocked L) positive (angles _ positive))

end CutOverlaps.Curve.Model