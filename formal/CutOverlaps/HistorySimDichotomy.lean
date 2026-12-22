import CutOverlaps.HistorySimDisk
import CutOverlaps.HistorySimRate

/-! Only a saturated proper invariant quotient can obstruct equality
in the plane below the ambient dimension. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open Past.Quotient
namespace Frame
variable {A : Type*} (q : Frame A)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (p : Process A)

theorem chi_pos : 0 < Natural.chi p q.marker := Past.positive_clock p q.clock

theorem dichotomy (hp : p.Positive) :
    ∃ D : ℝ, Ball.Exact (q.image p) D ∧ 0 ≤ D ∧ D ≤ 2 ∧
      D * Natural.chi p q.marker ≤ rateOf q.letter p ∧
      (D < 2 → (1 ≤ D → properGap (q.image p) q.marker D) →
        rateOf q.letter p = D * Natural.chi p q.marker) := by
  obtain ⟨r,h,cap⟩ := q.realized p hp
  have exactDim := q.exact_dim r p h
  exact ⟨_,exactDim,div_nonneg h.2.1 h.1.le,cap,Natural.lower_rate hp exactDim,
    q.equality p hp exactDim⟩

end Frame
end CutOverlaps.History.Sim
