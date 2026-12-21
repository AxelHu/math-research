import LabelledTrees

/-!
The one-generation binomial expectation, the sharp one-time rate
and the cost of finite stopping plans require no geometric input.
The two metric statements display the data still supplied on paper.
-/

namespace LabelledTreeStatements

open LabelledTrees Filter Topology MeasureTheory EMetric
open scoped ENNReal

example (M n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    others M p (n + 1) f =
      others M p n (fun z ↦ ∑ j ∈ Finset.range (M * z + (M - 1) + 1),
        p ^ j * (1 - p) ^ (M * z + (M - 1) - j) *
          ((M * z + (M - 1)).choose j) * f j) := rfl

/-- Here j is the number of paths other than the distinguished one. -/
example {M : ℕ} (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (others M (1 / M) n (fun j ↦
      if a < ((j : ℝ) + 1) / (n * (((M : ℝ) - 1) / (2 * M)) * K n)
        then 1 else 0)) / K n) atTop (𝓝 (-a)) :=
  critical_tail_rate hM ha hK hsmall

example {M : ℕ} {a b : ℝ} (hM : 2 ≤ M) (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / Real.log n ^ b ≤
      others M (1 / M) n (fun j ↦ if a * (n * (((M : ℝ) - 1) / (2 * M)) *
        Real.log (Real.log n)) < ((j : ℝ) + 1) then 1 else 0) :=
  loglog_tail hM ha hab

example {κ c δ : ℝ} {L : ℕ → ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) (hL : ∀ n, 0 < L n)
    (hdiv : ¬Summable (fun n ↦ L n ^ (-κ))) :
    ∃ (N : ℕ) (x : ℕ → ℝ), (∀ i < N, 1 < x i) ∧ x N ≤ 1 ∧ (∀ i ≤ N, 0 < x i) ∧
      ∀ S : ℕ → ℝ, S 0 ≤ 1 → (∀ i ≤ N + 1, 0 ≤ S i) →
        (∀ i ≤ N, S (i+1) ≤ S i) →
        (∀ i < N, S (i+1) ≤ S i * (1 - c * x i ^ (-κ))) →
        (∑ i ∈ Finset.range (N + 1), L i / x i * (S i - S (i + 1))) ≤ 2 * δ := by
  obtain ⟨N, x, hx, hs⟩ := finite_plan hκ hc hc' hδ hL hdiv
  exact ⟨N, x, hx.earlier, hx.last, hx.positive, fun S hi hn hd hh ↦ hs S ⟨hi, hn, hd, hh⟩⟩

variable {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

example (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (A : Ω → Set X) (h : ℝ≥0∞ → ℝ≥0∞)
    {κ c C : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc' : c < 1) (hC : 0 ≤ C)
    {L err : ℕ → ℝ} {r : ℕ → ℝ≥0∞} (hL : ∀ n, 0 < L n)
    (hr : Tendsto r atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0))
    (hd : ¬Summable (fun n ↦ L n ^ (-κ)))
    (ht : Transfer P Q A h κ c C L err r) :
    ∀ᵐ ω ∂P, Measure.mkMetric h (A ω) = 0 :=
  null_of_divergence hκ hc hc' hC hL hr he hd ht

example (P : Measure Ω) (μ : Ω → Measure X)
    (A : Ω → Set X) (h : ℝ≥0∞ → ℝ≥0∞) (bad : ℕ → ℕ → Ω → Set X)
    {B : ℕ} {L : ℕ → ℝ} {κ : ℝ} (hL : ∀ i, 0 < L i)
    (hsum : Summable (fun i ↦ L i ^ (-κ)))
    (hpos : ∀ᵐ ω ∂P, 0 < μ ω (A ω))
    (hm : ∀ M i ω, MeasurableSet (bad M i ω))
    (hc : ∀ᵐ ω ∂P, ∀ M, CellCover (μ ω) (fun i ↦ bad M i ω) h M B)
    (hb : ∀ M i, Measurable (fun ω ↦ μ ω (bad M i ω)))
    (htail : ∀ M, ∃ K : ℝ, 0 ≤ K ∧ ∀ i,
      (∫⁻ ω, μ ω (bad M i ω) ∂P) ≤ ENNReal.ofReal (K * L i ^ (-κ))) :
    ∀ᵐ ω ∂P, Measure.mkMetric h (A ω) = ⊤ :=
  infinite_of_convergence P μ A h bad hL hsum hpos hm hc hb htail

end LabelledTreeStatements
