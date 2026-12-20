import RankTwoDynamics.TailCap
import RankTwoDynamics.StableScalar

/-! Sharp quadratic and linear gaps in terms of the two largest
internal masses. A positive crossing probability guarantees that
both points in the formula may be chosen in the lattice. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (op : Operations X) (μ : ProbabilityMeasure X) (D : Dimension X)

theorem stable_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    {x y : X} (ht : TopPair (op.iterate μ n) D x y) :
    let ν := op.iterate μ n
    let d := chainOrPair (internal D ν) (point ν x) (point ν y)
    op.remaining μ n ^ 2 + internal D ν * d ≤ 2 * op.crossingProbability μ n ∧
    (Real.sqrt 2 - 1) * d ≤ Real.sqrt (2 * op.crossingProbability μ n) - op.remaining μ n := by
  let ν := op.iterate μ n
  let d := chainOrPair (internal D ν) (point ν x) (point ν y)
  have hh := stable_scalar (point_nonneg ν y) (ht.largest y ht.second)
    (point_pair_le ν D op hd ht.first ht.second ht.ne)
    (crossing_lower ν D op hd h ht.first ht.next)
    (op.remaining_nonneg μ n) (tail_internal op μ D hd h n) (tail_point μ D op hd h n ht.first)
  have hd' : 0 ≤ d := le_min (sub_nonneg.mpr (point_le ν D ht.first)) (pairPrice_nonneg _ _ _)
  refine ⟨hh, ?_⟩
  rcases (internal_nonneg D ν).eq_or_lt with he | hp
  · have h0 : d ≤ internal D ν - point ν x := min_le_left _ _
    have hz : d = 0 := by linarith only [he, h0, hd', point_nonneg ν x]
    change (Real.sqrt 2 - 1) * d ≤ _
    rw [hz, mul_zero]
    exact sub_nonneg.mpr (sharp_tail op μ D hd h n)
  exact stable_root hp (prob_nonneg ν) (prob_internal D ν h)
    (tail_internal op μ D hd h n) hd' hh

theorem stable_tail_exists (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    (hp : 0 < op.crossingProbability μ n) :
    let ν := op.iterate μ n
    ∃ x y : X, TopPair ν D x y ∧
      let d := chainOrPair (internal D ν) (point ν x) (point ν y)
      op.remaining μ n ^ 2 + internal D ν * d ≤ 2 * op.crossingProbability μ n ∧
      (Real.sqrt 2 - 1) * d ≤ Real.sqrt (2 * op.crossingProbability μ n) - op.remaining μ n := by
  obtain ⟨x, y, ht⟩ := top_pair (op.iterate μ n) D op hd h hp
  exact ⟨x, y, ht, stable_tail op μ D hd h n ht⟩

end LinearRate.RankTwo
