import AnalyticSpectrum.Uncross.Dimension
import AnalyticSpectrum.Uncross.Weak

/-! Existence of a simultaneous improvement supported on a single chain. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Test.continuous {g : X → ℝ} (hg : Continuous g) : Test g := by
  intro μ _
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_sublevel_closed [Nonempty X] {g : X → ℝ} (hg : LowerSemicontinuous g)
    (hi : Test g) (a : ℝ) :
    IsClosed {μ : ProbabilityMeasure X | (∫ x, g x ∂(μ : Measure X)) ≤ a} := by
  obtain ⟨x, _, hx⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
    (hg.lowerSemicontinuousOn Set.univ)
  have hb : ∀ y, g x ≤ g y := fun _ => hx (Set.mem_univ _)
  exact (weak_lsc hb hg hi).isClosed_preimage a

variable [Lattice X] [OrderClosedTopology X] [Nonempty X] {J : Type*}

/-- Simultaneously uncross an arbitrary family of submodular objectives.
Each objective has its own threshold, given by its value under the input law.
The rank-squared statistic can only increase. -/
theorem Dimension.ordered_law (D : Dimension X) (hc : Continuous D.score)
    (op : Operations X) (ξ : ProbabilityMeasure X) (g : J → X → ℝ)
    (hg : ∀ i, LowerSemicontinuous (g i)) (hi : ∀ i, Test (g i))
    (hs : ∀ i, Submodular (g i)) :
    ∃ μ : ProbabilityMeasure X, Ordered (μ : Measure X).support ∧
      (∀ i, (∫ x, g i x ∂(μ : Measure X)) ≤ ∫ x, g i x ∂(ξ : Measure X)) ∧
      (∫ x, D.score x ∂(ξ : Measure X)) ≤ ∫ x, D.score x ∂(μ : Measure X) := by
  let F : Set (ProbabilityMeasure X) :=
    ⋂ i, {ν | (∫ x, g i x ∂(ν : Measure X)) ≤ ∫ x, g i x ∂(ξ : Measure X)}
  have hF : IsClosed F := isClosed_iInter fun i => integral_sublevel_closed (hg i) (hi i) _
  have hξ : ξ ∈ F := by simp [F]
  let S : C(X, ℝ) := ⟨D.score, hc⟩
  have hS := ProbabilityMeasure.continuous_integral_continuousMap S
  obtain ⟨μ, hμ, hmax⟩ := hF.isCompact.exists_isMaxOn ⟨ξ, hξ⟩ hS.continuousOn
  have hb (i : J) : (∫ x, g i x ∂(μ : Measure X)) ≤ ∫ x, g i x ∂(ξ : Measure X) :=
    Set.mem_iInter.mp hμ i
  have hnew : op.uncross μ ∈ F :=
    Set.mem_iInter.mpr fun i => (op.integral_le μ (hi i) (hs i)).trans (hb i)
  exact ⟨μ, support_ordered (D.comparable_ae op μ (Test.continuous hc) (hmax hnew)),
    hb, hmax hξ⟩

end AnalyticSpectrum.Uncross
