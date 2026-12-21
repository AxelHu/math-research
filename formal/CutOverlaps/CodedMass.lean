import CutOverlaps.VariableTubes

noncomputable section

/-! Every coded path is in the support. Positivity of
the path cylinders suffices, since the image of each
word has diameter at most twice its scale. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
namespace CutOverlaps.Dictionary.Natural
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def image (p : Process A) := p.law.map (code r norm)

instance (p : Process A) : IsProbabilityMeasure (image r norm p) :=
  Measure.isProbabilityMeasure_map (measurable r norm).aemeasurable

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cylinder {n : ℕ} {x y : Path A} (e : block 0 n y = block 0 n x) :
    dist (code r norm y) (code r norm x) ≤ 2*Phase.period (L s n x) := by
  have sym : L s n y = L s n x := congrArg depth (multiply_depends s _ e)
  refine (dist_triangle _ (B s c n x) _).trans ?_
  rw [dist_comm (B s c n x),two_mul]
  have h := error r norm y n
  rw [sym,same_translation e] at h
  exact add_le_add h (error r norm x n)

theorem mass (hp : p.Positive) (x : Path A) {a : ℝ} (pos : 0 < a) :
    0 < (image r norm p).real (Metric.ball (code r norm x) a) := by
  obtain ⟨n,small⟩ := ((Ball.periods_zero.comp (grows r x)).eventually_lt_const
    (half_pos pos)).exists
  rw [image,measureReal_def,Measure.map_apply (measurable r norm) Metric.isOpen_ball.measurableSet]
  refine (p.cylinder_pos hp (block 0 n x)).trans_le (measureReal_mono ?_)
  intro y hy
  exact Metric.mem_ball.mpr ((cylinder r norm (show block 0 n y = block 0 n x from hy)).trans_lt
    (by change Phase.period (L s n x) < a/2 at small; linarith only [small]))

end CutOverlaps.Dictionary.Natural
