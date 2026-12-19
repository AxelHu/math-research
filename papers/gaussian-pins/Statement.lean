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
