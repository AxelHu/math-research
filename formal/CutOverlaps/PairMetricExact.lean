import CutOverlaps.PairMetricTransfer
import CutOverlaps.PairMetricView
import CutOverlaps.PastOneChart

/-! Exact dimensionality of the actual affine coding in any finite
dimension. No assumption is made on rotations or quotient dimensions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def metric_data {T : Finset (Axis K)} (h : detects T) : ScaleData (view r norm h) p where
  meas := view_measurable r norm h
  inj := injective norm
  χ := Natural.chi p s
  positive := positive_clock p r
  scale n x := (multiply s n x).ratio
  pos n x := (multiply s n x).pos
  rate := by
    simp only [RatioMark.cost_word]
    exact Natural.time_limit r p
  M := 1
  big := one_pos
  lower := by
    intro n x y e
    rw [one_mul]
    exact (common_distance r norm n x y e).ge
  upper := by
    intro n x y e
    rw [one_mul]
    exact (common_distance r norm n x y e).le

theorem exact_dimension :
    ∃ D : ℝ, Ball.Hausdorff (Natural.image r norm p) D ∧ 0 ≤ D ∧ D ≤ Fintype.card K := by
  obtain ⟨T,h⟩ := finite_directions K
  let d := metric_data r norm p h
  have measure : Ball.Hausdorff (Natural.image r norm p) d.dimension :=
    d.hausdorff (Natural.measurable r norm) (fun _ _ => rfl)
  refine ⟨_,measure,d.nonnegative,?_⟩
  have le := measure.positive univ (by simp)
  rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace] at le
  simpa only [ENNReal.toReal_ofReal d.nonnegative,ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by simp) le

end CutOverlaps.Dictionary.MetricCode
