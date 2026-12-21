import TwoLines

/-!
# Preprint 290, the exponential example

All the inputs below are explicit. The statement about the coordinate g
allows either orientation and does not assume global injectivity.
-/

open TwoLines MeasureTheory
open scoped ENNReal NNReal Pointwise

section

variable (N : ℕ) [NeZero N]

example : IsOpen U ∧ Convex ℝ U ∧ IsCompact box ∧ Set.InjOn H box :=
  ⟨isOpen_U, convex_U, isCompact_box, H_injOn⟩

example (i : Letter N) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    (4/9) * eps N * ‖w-v‖ ≤ ‖T i w - T i v‖ ∧
      ‖T i w - T i v‖ ≤ 4 * eps N * ‖w-v‖ :=
  ⟨T_norm_sub_ge i hw hv, T_norm_sub_le i hw hv⟩

example (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    f i z ∈ U ∧ H (f i z) = T i (H z) ∧
      HasDerivAt (f i) (df i z) z ∧ ConformalAt (f i) z ∧
      0 < ‖fderiv ℝ (f i) z‖ ∧ ‖fderiv ℝ (f i) z‖ < 1/20 :=
  ⟨f_mem_U i hz, H_f i hz, f_hasDerivAt i hz, f_conformalAt i hz, f_real_contraction i hz⟩

example (i : Letter N) :
    Set.InjOn (f i) box ∧ LipschitzOnWith (1/20 : ℝ≥0) (f i) box ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (f i)) box :=
  ⟨f_injOn i, f_lipschitzOnWith i, f_fderiv_lipschitz i⟩

example : Pairwise (fun i j : Letter N => Disjoint (f i '' box) (f j '' box)) :=
  strong_separation N

example : ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ Bornology.IsBounded V ∧ box ⊆ V ∧
    ∀ i : Letter N, AnalyticOnNhd ℂ (f i) V ∧ Set.MapsTo (f i) V U ∧
      Set.InjOn (f i) V ∧ (∀ z ∈ V, ConformalAt (f i) z) ∧
      LipschitzOnWith (1/20 : ℝ≥0) (f i) V :=
  common_extension N

example (g : ℂ → ℂ) (hg : ∀ z ∈ U, ConformalAt g z) :
    ∃ i : Letter N, ¬ ∃ (A : ℂ →L[ℝ] ℂ) (b : ℂ),
      ∀ z ∈ U, g (f i z) = A (g z) + b :=
  totally_nonlinear N g hg

example : (attractor N).Nonempty ∧ IsCompact (attractor N) ∧
    attractor N ⊆ U ∧ invEq N (attractor N) :=
  ⟨attractor_nonempty N, attractor_compact N, attractor_subset_U N, attractor_invEq N⟩

example {K : Set ℂ} (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    affineSpan ℝ K = ⊤ ∧ (∀ c : ℂ, ∀ r : ℝ, ¬ ∀ z ∈ K, dist z c = r) ∧
      Complex.im '' K = {Real.pi/4, -(Real.pi/4)} :=
  ⟨full_affine_span hK hi hne, no_circle hK hi hne, two_levels hK hi hne⟩

example (m : ℕ) : (Complex.im '' (m • attractor N)).ncard = m+1 ∧
    dimH (m • attractor N) ≤ 1 ∧ interior (m • attractor N) = ∅ :=
  ⟨sum_level_count (attractor_subset N) (attractor_invEq N) (attractor_nonempty N) m,
    sum_dimension (attractor_subset N) (attractor_invEq N) (attractor_nonempty N) m⟩

example : IsProbabilityMeasure (law N) ∧ NoAtoms (law N) ∧
    (law N).support = attractor N ∧
    law N = ((2 * (N : ℝ≥0∞))⁻¹) • ∑ i : Letter N, (law N).map (f i) :=
  ⟨inferInstance, inferInstance, law_support N, law_stationary N⟩

example : (law N).map Complex.im = (1/2 : ℝ≥0∞) •
    (Measure.dirac (Real.pi/4) + Measure.dirac (-(Real.pi/4))) :=
  projected_law N

example : ENNReal.ofReal (Real.log (2 * (N : ℝ)) / Real.log (2250 * (N : ℝ))) ≤
      dimLower (law N) ∧ dimLower (law N) ≤ dimUpper (law N) ∧
      dimUpper (law N) ≤ dimH (attractor N) ∧ dimH (attractor N) ≤
      ENNReal.ofReal (Real.log (2 * (N : ℝ)) / Real.log (250 * (N : ℝ))) :=
  law_dimension_bounds N

example : 13/25 < dimLower (law 1024) ∧
    dimLower (law 1024) ≤ dimUpper (law 1024) ∧
    dimUpper (law 1024) ≤ dimH (attractor 1024) ∧ dimH (attractor 1024) < 5/8 :=
  law_dimension_1024

example : dimUpper ((law N).map Complex.im) < min 1 (dimLower (law N)) ∧
    dimH (Complex.im '' attractor N) < min 1 (dimH (attractor N)) :=
  ⟨measure_projection_gap N, set_projection_gap N⟩

example {u v : ℂ} (hne : u ≠ v) (him : u.im = v.im) :
    dimLower (law N ∗ segmentLaw u v) = 1 ∧ dimUpper (law N ∗ segmentLaw u v) = 1 :=
  conv_segment_dimensions N hne him

example {u v : ℂ} (hne : u ≠ v) (him : u.im = v.im) :
    dimUpper (law N ∗ segmentLaw u v) <
      min 2 (dimLower (law N) + dimLower (segmentLaw u v)) ∧
    dimH (attractor N + (segmentLaw u v).support) <
      min 2 (dimH (attractor N) + dimH (segment ℝ u v)) :=
  ⟨measure_segment_gap N hne him, set_segment_gap N hne him⟩

example (hN : 563 ≤ N) :
    dimUpper (law N ∗ law N) < min 2 (dimLower (law N) + dimLower (law N)) ∧
    dimH (attractor N + attractor N) < min 2 (dimH (attractor N) + dimH (attractor N)) :=
  ⟨measure_sum_gap N hN, set_sum_gap N hN⟩

end


section

open Set Filter Topology TwoLines.Tangent

variable (N : ℕ) [NeZero N]

example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} {g : X → ℝ} (hF : Ergodic F μ) (hm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum F g n x / n) atTop (𝓝 (∫ y, g y ∂μ)) :=
  TwoLines.ErgodicAverage.ae_average_tendsto hF hm hg

example : 0 < lyapunov N ∧
    (∀ᵐ z ∂law N, Tendsto (fun r => Real.log ((law N).real (window z r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (Real.log (radix N) / lyapunov N))) :=
  ⟨lyapunov_pos N, law_exact N⟩

example {μ : Measure ℂ} [IsProbabilityMeasure μ] {s : ℝ} (h : ExactDimensional μ s) :
    dimLower μ = ENNReal.ofReal s ∧ dimUpper μ = ENNReal.ofReal s :=
  h.dimensions

example : 13/25 < dimensionRate 1024 ∧ dimensionRate 1024 < 5/8 ∧
    dimLower (law 1024) = ENNReal.ofReal (dimensionRate 1024) ∧
    dimUpper (law 1024) = ENNReal.ofReal (dimensionRate 1024) :=
  ⟨law_rate_1024.1, law_rate_1024.2, law_exact_dimensions 1024⟩

example {μ : Measure ℂ} [IsFiniteMeasure μ] {z : ℂ} (hz : z ∈ μ.support)
    (t : ℝ) {S : Set ↥box} (hs : MeasurableSet S) :
    (boxScenery μ z t : Measure ↥box) S =
      μ ((fun y : ↥box => z + (dyadicRadius t : ℂ) * y.val) '' S) /
        μ (window z (dyadicRadius t)) :=
  boxScenery_apply hz t hs

example {μ : Measure ℂ} [IsFiniteMeasure μ] {z : ℂ} (hz : z ∈ μ.support)
    {T : ℝ} (hT : 0 < T) {S : Set (ProbabilityMeasure ↥box)} (hs : MeasurableSet S) :
    (empirical (boxScenery_measurable hz) T : Measure (ProbabilityMeasure ↥box)) S =
      volume ((boxScenery μ z) ⁻¹' S ∩ Ico 0 T) / ENNReal.ofReal T :=
  empirical_apply (boxScenery_measurable hz) hT hs

example {u v : ℂ} (hne : u ≠ v) :
    ∀ᵐ z ∂segmentLaw u v, ∀ P : TwoLines.Tangent.Distribution,
      IsTangentDistribution (segmentLaw u v) z P ↔
        P = TwoLines.Tangent.atom (inBox (diameterLaw u v)) :=
  segmentLaw_unique_tangent hne

example {u v : ℂ} (hne : u ≠ v) :
    ∀ᵐ z ∂segmentLaw u v, ∀ P : TwoLines.Tangent.Distribution,
      IsTangentDistribution (segmentLaw u v) z P →
        ∀ᵐ (η : ProbabilityMeasure ↥box) ∂(P : Measure (ProbabilityMeasure ↥box)),
          dimLower (η : Measure ↥box) = dimLower (segmentLaw u v) :=
  segmentLaw_tangentRegular hne

example {z : ℂ} (hz : z ∈ testLength.support) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal r ≤ testLength (window z r) ∧
    testLength (window z r) ≤ ENNReal.ofReal (2*r) :=
  test_mass_bounds hz hr

example {μ : Measure ℂ} [IsProbabilityMeasure μ] {u v : ℂ} (hne : u ≠ v)
    (him : u.im = v.im) (hK : (Complex.im '' μ.support).Finite) :
    ExactDimensional (μ ∗ segmentLaw u v) 1 :=
  exact_convolution_of_finite_heights hne him hK

example {u v : ℂ} (hne : u ≠ v) (him : u.im = v.im) :
    ExactDimensional (law N ∗ segmentLaw u v) 1 ∧
    dimH (attractor N + (segmentLaw u v).support) = 1 := by
  refine ⟨conv_segment_exact N hne him, ?_⟩
  rw [segmentLaw_support]
  exact horizontal_segment_sum
    (finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N))
    (attractor_nonempty N) hne him

example : dimLower ((law N).map Complex.im) = 0 ∧
    dimUpper ((law N).map Complex.im) = 0 ∧ dimH (Complex.im '' attractor N) = 0 :=
  ⟨(projected_measure_dimensions N).1, (projected_measure_dimensions N).2,
    vertical_dimension (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)⟩

example (p q : ℂ) : ¬ ∀ᵐ z ∂law N, z ∈ affineSpan ℝ ({p,q} : Set ℂ) :=
  (law_no_affine_carrier N).no_line p q

example : law N {z | z.im = Real.pi/4} = 1/2 ∧ law N {z | z.im = -(Real.pi/4)} = 1/2 :=
  law_height_masses N

example : SelfConformal (f (N := N)) (law N) ∧
    TotallyNonlinear (f (N := N)) ∧
    (∃ i : Letter N, ¬ SimilarityOnSquare (f i)) ∧
    NoAffineCarrier (law N) ∧ NoCircleCarrier (law N) ∧
    PlanarAttractor (f (N := N)) (attractor N) ∧
    affineSpan ℝ (attractor N) = ⊤ ∧
    (∀ c : ℂ, ∀ r : ℝ, ¬ ∀ z ∈ attractor N, dist z c = r) ∧
    OrthogonalCoordinate Complex.im ∧
    dimLower ((law N).map Complex.im) < min 1 (dimLower (law N)) ∧
    dimH (Complex.im '' attractor N) < min 1 (dimH (attractor N)) :=
  projection_witness N

example : SelfConformal (f (N := N)) (law N) ∧ TotallyNonlinear (f (N := N)) ∧
    NoAffineCarrier (law N) ∧ ExactDimensional (law N) (dimensionRate N) ∧
    testLength.support ⊆ U ∧ TangentRegular testLength ∧ ExactDimensional testLength 1 ∧
    ExactDimensional (law N ∗ testLength) 1 ∧
    dimLower (law N ∗ testLength) < min 2 (dimLower (law N) + dimLower testLength) :=
  ⟨law_selfConformal N, system_totally_nonlinear N, law_no_affine_carrier N, law_exact N,
    test_support, test_tangentRegular, test_exact, test_conv_exact N, length_resonance N⟩

example : ¬ AffineSupportProposal := not_affineSupportProposal

example (hN : 563 ≤ N) :
    SelfConformal (f (N := N)) (law N) ∧
    TotallyNonlinear (f (N := N)) ∧
    ExactDimensional (law N) (dimensionRate N) ∧
    PlanarAttractor (f (N := N)) (attractor N) ∧
    ¬ ParallelLineCarriers (law N) (law N) ∧
    ¬ ParallelLineCover (attractor N) (attractor N) ∧
    ¬ DissonanceIdentity (law N) (law N) ∧
    dimH (attractor N + attractor N) < min 2 (dimH (attractor N) + dimH (attractor N)) :=
  self_sum_witness N hN

end

#print axioms TwoLines.f_hasDerivAt
#print axioms TwoLines.common_extension
#print axioms TwoLines.f_fderiv_lipschitz
#print axioms TwoLines.strong_separation
#print axioms TwoLines.totally_nonlinear
#print axioms TwoLines.eq_attractor
#print axioms TwoLines.full_affine_span
#print axioms TwoLines.no_circle
#print axioms TwoLines.sum_level_count
#print axioms TwoLines.law_stationary
#print axioms TwoLines.law_support
#print axioms TwoLines.law_dimension_bounds
#print axioms TwoLines.law_dimension_1024
#print axioms TwoLines.projected_law
#print axioms TwoLines.measure_projection_gap
#print axioms TwoLines.set_projection_gap
#print axioms TwoLines.conv_segment_dimensions
#print axioms TwoLines.measure_segment_gap
#print axioms TwoLines.set_segment_gap
#print axioms TwoLines.measure_sum_gap
#print axioms TwoLines.set_sum_gap
#print axioms TwoLines.ErgodicAverage.ae_average_tendsto
#print axioms TwoLines.shift_ergodic
#print axioms TwoLines.cell_sandwich
#print axioms TwoLines.law_exact
#print axioms TwoLines.ExactDimensional.dimensions
#print axioms TwoLines.law_exact_dimensions
#print axioms TwoLines.law_rate_1024
#print axioms TwoLines.boxScenery_apply
#print axioms TwoLines.boxScenery_measurable
#print axioms TwoLines.Tangent.empirical_apply
#print axioms TwoLines.segmentLaw_unique_tangent
#print axioms TwoLines.segmentLaw_tangentRegular
#print axioms TwoLines.test_mass_bounds
#print axioms TwoLines.segmentLaw_exact
#print axioms TwoLines.exact_convolution_of_finite_heights
#print axioms TwoLines.law_selfConformal
#print axioms TwoLines.system_totally_nonlinear
#print axioms TwoLines.nonsimilarity_branch
#print axioms TwoLines.law_no_affine_carrier
#print axioms TwoLines.law_height_masses
#print axioms TwoLines.exponential_witness
#print axioms TwoLines.not_affineSupportProposal
#print axioms TwoLines.exact_first_example
#print axioms TwoLines.horizontal_segment_sum
#print axioms TwoLines.projected_measure_dimensions
#print axioms TwoLines.projection_witness
#print axioms TwoLines.self_sum_witness
