import ConformalFibres.Disintegration

/-! A direct interface for continuous codings. The only analytic hypotheses
are normalized densities on chart cylinders and one uniform Lp bound below
each such cylinder. The shrinking sequence and domination are derived. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y]

/-- All regular chart cylinders can be enumerated, with repetitions.
The diameter is the diameter in the target, and may vary between cylinders
of the same depth. -/
structure ChartBounds (P : Measure Ω) (π : Ω → X) (F : X → Y)
    (R : Set X) (m : Measure Y) where
  cylinder : ℕ → Set Ω
  continuousCode : Continuous π
  continuousObservation : Continuous F
  onto : Function.Surjective π
  regular : ∀ᵐ ω ∂P, π ω ∈ R
  compact : ∀ i, IsCompact (cylinder i)
  isOpen : ∀ i, IsOpen (cylinder i)
  nonempty : ∀ i, (cylinder i).Nonempty
  inside : ∀ i, π '' cylinder i ⊆ R
  basis : ∀ ω, π ω ∈ R → ∀ U : Set Ω, IsOpen U → ω ∈ U →
    ∃ i, ω ∈ cylinder i ∧ cylinder i ⊆ U
  density : ℕ → Y → ℝ≥0∞
  measurable : ∀ i, Measurable (density i)
  normalized : ∀ i, m.withDensity (density i) =
    (P (cylinder i))⁻¹ • (P.restrict (cylinder i)).map (F ∘ π)
  moment : ∀ i, ∃ (p q : ℝ) (C : ℝ≥0∞), p.HolderConjugate q ∧ C ≠ ∞ ∧
    ∀ j, cylinder j ⊆ cylinder i → ∀ y ∈ (F ∘ π) '' cylinder j,
      (∫⁻ z, density j z ^ p ∂m) ^ (1 / p) ≤
        C / m (closedBall y (Metric.diam ((F ∘ π) '' cylinder j))) ^ (1 / q)

namespace ChartBounds

variable {P : Measure Ω} {π : Ω → X} {F : X → Y} {R : Set X} {m : Measure Y}
  (d : ChartBounds P π F R m)

abbrev diameter (i : ℕ) := Metric.diam ((F ∘ π) '' d.cylinder i)

theorem compact_image (i : ℕ) : IsCompact ((F ∘ π) '' d.cylinder i) :=
  (d.compact i).image (d.continuousObservation.comp d.continuousCode)

variable [BorelSpace Ω] [BorelSpace Y] [IsFiniteMeasure P] [P.IsOpenPosMeasure]

theorem normalized_ball (i : ℕ) {y : Y} (hy : y ∈ (F ∘ π) '' d.cylinder i) :
    (m.withDensity (d.density i)) (closedBall y (d.diameter i)) = 1 := by
  have hmeas := (d.continuousObservation.comp d.continuousCode).measurable
  have hsub : d.cylinder i ⊆ (F ∘ π) ⁻¹' closedBall y (d.diameter i) := by
    intro ω hω
    exact Metric.mem_closedBall.mpr
      (Metric.dist_le_diam_of_mem (d.compact_image i).isBounded
        (mem_image_of_mem (F ∘ π) hω) hy)
  rw [d.normalized, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas measurableSet_closedBall,
      Measure.restrict_apply (hmeas measurableSet_closedBall),
      inter_eq_right.mpr hsub]
  exact ENNReal.inv_mul_cancel ((d.isOpen i).measure_pos P (d.nonempty i)).ne'
    (measure_ne_top P _)

variable [NoAtoms m]

theorem diameter_pos (i : ℕ) : 0 < d.diameter i := by
  obtain ⟨ω, hω⟩ := d.nonempty i
  have hmass := d.normalized_ball i (mem_image_of_mem (F ∘ π) hω)
  by_contra h
  have hd : d.diameter i = 0 := le_antisymm (not_lt.mp h) Metric.diam_nonneg
  rw [hd, closedBall_zero, withDensity_absolutelyContinuous m (d.density i)
    (measure_singleton _)] at hmass
  exact zero_ne_one hmass

theorem shrinking (i : ℕ) {ω : Ω} (hω : ω ∈ d.cylinder i) :
    ∃ a : ℕ → ℕ, Tendsto (fun n => d.diameter (a n)) atTop (𝓝[>] 0) ∧
      ∀ n, ω ∈ d.cylinder (a n) ∧ d.cylinder (a n) ⊆ d.cylinder i := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by intro n; unfold ε; positivity
  have hc := d.continuousObservation.comp d.continuousCode
  have hR := d.inside i (mem_image_of_mem π hω)
  have hchoice : ∀ n, ∃ j, ω ∈ d.cylinder j ∧ d.cylinder j ⊆ d.cylinder i ∩
      (F ∘ π) ⁻¹' ball (F (π ω)) (ε n) := by
    intro n
    exact d.basis ω hR _ ((d.isOpen i).inter (isOpen_ball.preimage hc))
      ⟨hω, mem_ball_self (hε n)⟩
  choose a ha hsub using hchoice
  refine ⟨a, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall
    (fun n => d.diameter_pos (a n))⟩, fun n => ⟨ha n, (hsub n).trans inter_subset_left⟩⟩
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun n => ε n + ε n) atTop (𝓝 0) := by
    simpa using hlim.add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => Metric.diam_nonneg) (fun n => ?_)
  apply Metric.diam_le_of_forall_dist_le (add_nonneg (hε n).le (hε n).le)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact (dist_triangle_right _ _ (F (π ω))).trans
    (add_le_add (mem_ball.mp (hsub n hu).2).le (mem_ball.mp (hsub n hv).2).le)

end ChartBounds
end ConformalFibres
