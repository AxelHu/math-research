import CutOverlaps.PairSliceRaw
import CutOverlaps.PairMetricSimilarity

/-! Simultaneous exact dimensionality of all invariant projections
and the corresponding disintegrations. Ordinary quotient minima
hold under sublinear entropy of the orthogonal products. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem general (hp : p.Positive) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ (ordinary s b p ↔ strictEndpoint s b p) := by
  obtain ⟨h,iff⟩ := arbitrary_formula pos small iso p hp b
  exact ⟨h,fibre_formula p small,iff⟩

theorem zero_rotation (hp : p.Positive) (zero : rateOf U p = 0) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ ordinary s b p := by
  obtain ⟨h,minima⟩ := zero_formula pos small iso p hp zero b
  exact ⟨h,fibre_formula p small,minima⟩


end CutOverlaps.Dictionary.MetricCode
