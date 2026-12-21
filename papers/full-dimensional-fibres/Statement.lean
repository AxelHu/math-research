import FullFibres

/-! The common test subsequence and every positive fibre, with the geometric
failure budget of Section 2 and the normalised restrictions of Section 3. -/

namespace FullFibresStatements

open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

example
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → ℕ → Set Ω)
    (hbound : ∀ i n, P (E i n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 2))
    (μ : Measure X) [IsProbabilityMeasure μ] (K : ℕ → Set X) (G : Set X)
    (hclosed : ∀ i, IsClosed (K i)) (hsub : ∀ i, K i ⊆ G)
    (hpos : ∀ i, 0 < μ.real (K i))
    (hmass : Tendsto (fun i => μ.real (K i)) atTop (𝓝 1))
    (ε : ℕ → ℝ) (hε : Summable ε)
    (φ : Ω → ℕ → Y → X → ℝ) (h : Ω → ℕ → Y → ℝ) (g : Ω → Y → ℝ)
    (hkernel : ∀ᵐ ω ∂P, ∀ n, (∀ y, Integrable (φ ω n y) μ) ∧
      ∃ C, ∀ y x, ‖φ ω n y x‖ ≤ C)
    (hstep : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i, ω ∉ E i n → ∀ y,
      dist ((∫ x in K i, φ ω n y x ∂μ) / μ.real (K i))
           ((∫ x in K i, φ ω (n + 1) y x ∂μ) / μ.real (K i)) ≤ ε n)
    (hlim : ∀ᵐ ω ∂P, ∀ i y, Tendsto (fun n =>
        (∫ x in K i, φ ω n y x ∂μ) / μ.real (K i))
      atTop (𝓝 (h ω i y)))
    (hbase : ∀ᵐ ω ∂P, ∀ y, Tendsto (fun n => ∫ x, φ ω n y x ∂μ) atTop (𝓝 (g ω y))) :
    ∀ᵐ ω ∂P, ∃ u : ℕ → ℕ, StrictMono u ∧
      TendstoUniformly (fun j y => μ.real (K (u j)) * h ω (u j) y)
        (g ω) atTop ∧
      ∀ y, 0 < g ω y → ∀ (ν : ProbabilityMeasure X)
        (σ : ℕ → ProbabilityMeasure X) (c : ℕ → ℝ),
        Tendsto σ atTop (𝓝 ν) → Tendsto c atTop (𝓝 (g ω y)) →
        (∀ i, Tendsto (fun m => c m * (σ m : Measure X).real (K i))
          atTop (𝓝 (μ.real (K i) * h ω i y))) → (ν : Measure X) G = 1 := by
  have hδ : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2)) ≠ ∞ := by
    simp_rw [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    finiteness
  exact FullFibres.all_positive_fibres P E _ hδ hbound μ K G hclosed hsub hpos hmass ε hε
    φ h g hkernel hstep hlim hbase

end FullFibresStatements
