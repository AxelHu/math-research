import LabelledTrees.FinitePlan
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arbitrarily slow divergence still gives a null image

The trial law Q can live on a different space from the law P of the set.
The finite cover inequality is the transfer supplied by size bias and
the timeout estimate. No infinite-level measure bound is assumed.
-/

namespace LabelledTrees

open Filter MeasureTheory Set Topology Metric EMetric
open scoped ENNReal

variable {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Expected cover bound with no measurability assumption on the map
ω ↦ Hausdorff measure. Only the finite costs have to be measurable. -/
theorem null_from_covers (P : Measure Ω) (A : Ω → Set X)
    (h : ℝ≥0∞ → ℝ≥0∞) {r : ℕ → ℝ≥0∞} {a : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (covers : ∀ k : ℕ, ∃ (n : ℕ) (U : Ω → Fin n → Set X),
      (∀ ω, A ω ⊆ ⋃ i, U ω i) ∧ (∀ ω i, ediam (U ω i) ≤ r k) ∧
      Measurable (fun ω ↦ ∑ i, h (ediam (U ω i))) ∧
      (∫⁻ ω, ∑ i, h (ediam (U ω i)) ∂P) ≤ ENNReal.ofReal (a k)) :
    ∀ᵐ ω ∂P, Measure.mkMetric h (A ω) = 0 := by
  choose n U hcover hdiam hmeas hexp using covers
  let f (k : ℕ) (ω : Ω) := ∑ i, h (ediam (U k ω i))
  have hf : ∀ k, Measurable (f k) := hmeas
  have he : Tendsto (fun k ↦ ENNReal.ofReal (a k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
  have hi : ∫⁻ ω, liminf (fun k ↦ f k ω) atTop ∂P = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (lintegral_liminf_le hf).trans
    exact (liminf_le_liminf (Eventually.of_forall hexp)).trans he.liminf_eq.le
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hf)).mp hi] with ω hω
  apply nonpos_iff_eq_zero.mp
  have hz : liminf (fun k ↦ f k ω) atTop = 0 := hω
  exact (Measure.mkMetric_le_liminf_sum (ι := fun k ↦ Fin (n k)) (A ω) r hr
    (fun k ↦ U k ω) (Eventually.of_forall fun k ↦ hdiam k ω)
    (Eventually.of_forall fun k ↦ hcover k ω) h).trans hz.le

/-- Histories still active at the beginning of the next trial form a
subset of the current histories that did not see a high score. -/
structure Trials (Q : Measure Ξ) (κ c : ℝ) (N : ℕ) (x : ℕ → ℝ)
    (live : ℕ → Set Ξ) (score : ℕ → Ξ → ℝ) : Prop where
  subset : ∀ i ≤ N, live (i + 1) ⊆ live i ∩ {ξ | score i ξ < x i}
  misses : ∀ i < N, Q.real (live i ∩ {ξ | score i ξ < x i}) ≤
    Q.real (live i) * (1 - c * x i ^ (-κ))

variable {Q : Measure Ξ} [IsProbabilityMeasure Q]

theorem Trials.survival {κ c : ℝ} {N : ℕ} {x : ℕ → ℝ}
    {live : ℕ → Set Ξ} {score : ℕ → Ξ → ℝ}
    (W : Trials Q κ c N x live score) :
    Survival N x κ c (fun i ↦ Q.real (live i)) where
  initial := measureReal_le_one
  nonneg _ _ := ENNReal.toReal_nonneg
  decreases i hi := ENNReal.toReal_mono (measure_ne_top Q _)
    (measure_mono ((W.subset i hi).trans inter_subset_left))
  hazard i hi := (ENNReal.toReal_mono (measure_ne_top Q _)
    (measure_mono (W.subset i hi.le))).trans (W.misses i hi)

/-- A finite experiment transfers a weighted hit bound and a timeout
error back to an actual cover in the original space. -/
def Transfer (P : Measure Ω) (Q : Measure Ξ) (A : Ω → Set X)
    (h : ℝ≥0∞ → ℝ≥0∞) (κ c C : ℝ) (L err : ℕ → ℝ) (r : ℕ → ℝ≥0∞) : Prop :=
  ∀ (k N : ℕ) (x : ℕ → ℝ), Rule N x →
    ∃ (live : ℕ → Set Ξ) (score : ℕ → Ξ → ℝ) (n : ℕ) (U : Ω → Fin n → Set X),
      Trials Q κ c N x live score ∧
      (∀ ω, A ω ⊆ ⋃ i, U ω i) ∧ (∀ ω i, ediam (U ω i) ≤ r k) ∧
      Measurable (fun ω ↦ ∑ i, h (ediam (U ω i))) ∧
      (∫⁻ ω, ∑ i, h (ediam (U ω i)) ∂P) ≤ ENNReal.ofReal
        (C * (∑ i ∈ Finset.range (N + 1), L (i + k) / x i *
          (Q.real (live i) - Q.real (live (i + 1)))) + err k)

/-- Divergent half of the gauge test from finite trial and cover data.
This is a statement about the actual metric Hausdorff measure. -/
theorem null_of_divergence {P : Measure Ω} {A : Ω → Set X}
    {h : ℝ≥0∞ → ℝ≥0∞} {r : ℕ → ℝ≥0∞} {L err : ℕ → ℝ}
    {κ c C : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc' : c < 1) (hC : 0 ≤ C)
    (hL : ∀ i, 0 < L i) (hr : Tendsto r atTop (𝓝 0))
    (he : Tendsto err atTop (𝓝 0)) (hd : ¬Summable (fun i ↦ L i ^ (-κ)))
    (ht : Transfer P Q A h κ c C L err r) :
    ∀ᵐ ω ∂P, Measure.mkMetric h (A ω) = 0 := by
  let δ (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have hd0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun k ↦ C * (2 * δ k) + err k) atTop (𝓝 0) := by
    simpa using ((hd0.const_mul 2).const_mul C).add he
  apply null_from_covers P A h hr ha
  intro k
  have hshift : ¬Summable (fun i ↦ L (i + k) ^ (-κ)) :=
    fun hs ↦ hd ((summable_nat_add_iff (f := fun i ↦ L i ^ (-κ)) k).mp hs)
  have hδ : 0 < δ k := by unfold δ; positivity
  obtain ⟨N, x, rule, plan⟩ := finite_plan hκ hc hc' hδ (fun i ↦ hL (i + k)) hshift
  obtain ⟨live, score, n, U, trial, hcov, hdiam, hm, hcost⟩ := ht k N x rule
  refine ⟨n, U, hcov, hdiam, hm, hcost.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul_of_nonneg_left (plan _ trial.survival) hC) le_rfl)

end LabelledTrees
