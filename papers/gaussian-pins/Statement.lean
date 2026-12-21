import GaussianPins

/-! Public statements. No geometric or dimension theorem is assumed. -/
open GaussianPins Complex MeasureTheory Measure Metric Set
open scoped NNReal ENNReal

theorem zero_length_169 :
  ∃ (A : Set ℂ) (r : ℝ) (u : Circle) (d : Fin 169 → ℂ) (G : Set Circle),
    IsCompact A ∧ A.Nonempty ∧ 1 < dimH A ∧
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    A = ⋃ i, (fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A ∧
    (∀ i j, i ≠ j → Disjoint ((fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A)
      ((fun z => d j + (r:ℂ)*(u:ℂ)*z) '' A)) ∧
    IsGδ G ∧ Dense G ∧ ∀ v ∈ G, volume (project v '' A) = 0 := null_example

theorem opposite_lengths :
  ∃ (m : ℕ) (r : ℝ) (u : Circle) (s : ℝ≥0) (d e : Fin m → ℂ)
    (A B : Set ℂ) (μ ν : Measure ℂ) (G : Set Circle),
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧ 1 < s ∧ s < 2 ∧
    GaussianPins.Regular r u s d A μ ∧ GaussianPins.Regular r u s e B ν ∧
    IsGδ G ∧ Dense G ∧
    (∀ v ∈ G, volume (project v '' A) = 0 ∧ ν.map (project v) ⟂ₘ volume) ∧
    (∀ v : Circle, ∃ a b : ℝ, a < b ∧ Icc a b ⊆ project v '' B ∧
      Icc a b ⊆ (ν.map (project v)).support) := twin_examples

#print GaussianPins.Regular
#print GaussianPins.project
#print axioms zero_length_169
#print axioms opposite_lengths

#check GaussianPins.DarkDimensions.rational_dimensions
#check GaussianPins.DarkDimensions.dense_null_dimensions
/-- Paper 153, Theorem 1.1 with the geometric witnesses expanded. -/
theorem matched_approximation :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ t ∈ Icc (1:ℝ) 2, ∀ ε : ℝ, 0 < ε →
      ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ |(s:ℝ)-t| < ε ∧
        ∃ (c : ℕ) (r : ℝ) (u : Circle) (d e : Fin c → ℂ) (A B : Set ℂ)
          (μ ν : Measure ℂ) (z : ℂ),
          0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
          (∀ i, GaussianPins.lattice (d i)) ∧ (∀ i, GaussianPins.lattice (e i)) ∧
          GaussianPins.lattice z ∧ z⁻¹ = (r:ℂ)*(u:ℂ) ∧
          GaussianPins.Regular r u s d A μ ∧ GaussianPins.Regular r u s e B ν ∧
          (∀ v ∈ G, volume (project v '' A) = 0 ∧ ν.map (project v) ⟂ₘ volume) ∧
          (∀ v : Circle, ∃ x z : ℝ, x < z ∧ Icc x z ⊆ project v '' B ∧
            Icc x z ⊆ (ν.map (project v)).support) :=
  GaussianPins.Thin.matched_dense_dimensions

#print axioms matched_approximation

/-! Prescribed sizes and rational dimensions. -/
#check GaussianPins.System.singular_of_moment
#check GaussianPins.System.moment_of_factors
#check ExactPins.center_half
#check ExactPins.majority
#check ExactPins.layout_gap
#check ExactPins.Plan.spaced
#check ExactPins.Plan.net
#check ExactPins.Plan.factors
#check ExactPins.Plan.singular
#check ExactPins.Plan.interval
#check ExactPins.common_residual
#check ExactPins.Plan.matched
#check ExactPins.consecutive
#check ExactPins.common_interval
#check ExactPins.matched_rational_dimensions
#print ExactPins.Matched
#print ExactPins.Plan
#print ExactPins.Admissible
#print ExactPins.common

/-! A single replacement of a translation. -/
#check OnePin.zero_gdelta
#check OnePin.empty_gdelta
#check OnePin.length_dichotomy
#check OnePin.interval_dichotomy
#check OnePin.Family.exchange
#check OnePin.Family.spaced
#check OnePin.Family.singular
#check OnePin.residual
#check OnePin.Family.switches
#check OnePin.exact_size_switches
#check OnePin.rational_switches
#print OnePin.ThreePairs
#print OnePin.ByLength
#print OnePin.ByInterior
#print OnePin.Switch
#print OnePin.DiffersOnce
#print OnePin.FullLength
#print OnePin.FullInterval
#print OnePin.Width
#print OnePin.shadow

/-! Critical Hausdorff measure on the fibres. -/
#check FibreCost.almost_cover
#check FibreCost.charge_integral
#check FibreCost.lower_fibre
#check FibreCost.majorant
#check FibreCost.null_slices
#check FibreCost.singular_slices
#check FibreCost.real_slices
#check FibreCost.critical_projection
#check FibreCost.lift_switch
#check FibreCost.interval_pair
#check FibreCost.rational_intervals
#print FibreCost.Growth
#print FibreCost.slice
#print FibreCost.Critical
#print FibreCost.PositiveSlices

/-! The common set of directions, uniform interval widths and critical slices. -/
#check ExactPins.window_nonempty
#check ExactPins.window_53
#check ExactPins.scaled_window
#check ExactPins.uniform_window
#check FibreCost.singular_of_null_image
#check FibreCost.uniform_pair
#check FibreCost.prescribed
#check FibreCost.at_scale
#check FibreCost.exact_all_pairs
#check FibreCost.rational_all_pairs

#print FibreCost.UniformPair
#print FibreCost.OnDirections
#print FibreCost.AllPairs
