import UniformInverseImages

/-! A single event for all weights in a countable family and all target values.
The conditional kernel p j is indexed by the first unexposed level. -/

namespace UniformInverseImagesStatements

open Filter MeasureTheory Real UniformInverseImages
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]

example {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Ω → X → Y) (φ : I → X → ℝ) (g : Ω → I → Y → ℝ)
    (p : Ω → ℕ → Y → X → ℝ) (R : ℕ → Finset X) (h s a : ℝ) (hh : 0 < h) (ha : 0 ≤ a)
    (hφ : ∀ i x, 0 ≤ φ i x) (hcont : ∀ i, UniformContinuous (φ i))
    (hnet : ∀ n : ℕ, ∀ x, ∃ z ∈ R n, dist x z ≤ 2 * exp (-h * n))
    (hg : ∀ i, ∀ᵐ ω ∂P, ∀ y, 0 ≤ g ω i y)
    (hw : ∀ i (k : ℕ), ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Nonempty (Window μ (F ω) (φ i) (g ω i) (p ω) (R n) (exp (-h * n)) s a
        (1 / ((k : ℝ) + 1) * n) n)) :
    ∀ᵐ ω ∂P, ∀ i,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y,
        ((hits (R n) (exp (-h * n)) (F ω) (φ i) y).card : ℝ) ≤
          8 * exp (ε * n) * (1 + exp (a * n) * g ω i y)) ∧
      (∀ y, dimH {x | 1/2 ≤ φ i x ∧ F ω x = y} ≤
        ENNReal.ofReal ((if g ω i y = 0 then 0 else a) / h)) ∧
      (∀ y, g ω i y = 0 → dimH {x | 1/2 ≤ φ i x ∧ F ω x = y} = 0) := by
  filter_upwards [common_event P μ F φ g p R h s a hh ha hφ hcont hnet hg hw] with ω he i
  exact ⟨uniform_tube_bound (he i), fibre_dimension_bound (he i), zero_fibre (he i)⟩

example {μ : Measure X} [IsFiniteMeasure μ] {F : X → Y} {g : Y → ℝ} {p : ℕ → Y → X → ℝ}
    {R : ℕ → Finset X} {h s a : ℝ} (D : Estimates μ F (fun _ => 1) g p R h s a)
    (y : Y) (hy : g y = 0) :
    dimH (F ⁻¹' {y}) = 0 := by
  have h := zero_fibre D y hy
  have hhalf : (1 : ℝ)/2 ≤ 1 := by norm_num
  simpa only [hhalf, true_and, Set.preimage, Set.mem_singleton_iff] using h

end UniformInverseImagesStatements
