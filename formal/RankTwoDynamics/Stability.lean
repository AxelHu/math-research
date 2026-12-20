import RankTwoDynamics.StableTail
import RankTwoDynamics.StableStep
import RankTwoDynamics.NearestExtremizers

/-! Rank-two stability, with the distances defined by optimization
over probability laws. The witness is valid simultaneously for all
measurable events on the original space. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (op : Operations X) (μ : ProbabilityMeasure X) (D : Dimension X)

theorem stability (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    (hp : 0 < op.crossingProbability μ n) :
    let ν := op.iterate μ n
    let r := internal D ν
    let p := op.crossingProbability μ n
    let T := op.remaining μ n
    ∃ d B : ℝ,
      IsLeast (costs ν (fun ξ => prob ξ = 0 ∨ twins D ξ)) d ∧
      IsLeast (costs ν (twins D)) B ∧
      T^2 + r*d ≤ 2*p ∧
      (Real.sqrt 2 - 1)*d ≤ Real.sqrt (2*p)-T ∧
      op.crossingProbability μ (n+1) ≤ p * (stepFactor p - defectFactor r p * B^2) ∧
      op.crossingProbability μ (n+1) ≤ p * (stepFactor p - ((2-Real.sqrt 2)/r - 1/2) * B^2) := by
  let ν := op.iterate μ n
  obtain ⟨x, y, ht⟩ := top_pair ν D op hd h hp
  have hh := stable_tail op μ D hd h n ht
  have he : op.crossingProbability μ (n+1) = prob (op.uncross ν) := by
    rw [show op.crossingProbability μ (n+1) = prob (op.iterate μ (n+1)) by rfl,
      op.iterate_succ]
  rw [he]
  exact ⟨_, _, nearest_equality ν D op hd h ht, nearest_twins ν D op hd h ht, hh.1, hh.2,
    stable_step ν D op hd h hp ht, stable_step_mass ν D op hd h hp ht⟩

end LinearRate.RankTwo
