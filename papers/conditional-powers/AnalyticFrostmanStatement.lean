import ConditionalPowers.FrostmanTests

open Set MeasureTheory Measure Metric
open scoped ENNReal NNReal
open ConditionalPowers.AnalyticFrostman

variable {b : ℕ} {S : Set (EuclideanSpace ℝ (Fin b))} {p : ℝ≥0}

example (an : AnalyticSet S) :
    hausdorffMeasure (p : ℝ) S ≠ 0 ↔
    ∃ (K : Set (EuclideanSpace ℝ (Fin b))) (ν : Measure (EuclideanSpace ℝ (Fin b))) (C : ℝ),
      IsCompact K ∧ K ⊆ S ∧ IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ K) ∧ 1 ≤ C ∧
      ∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ) :=
  iff_compact an

example (an : AnalyticSet S) :
    hausdorffMeasure (p : ℝ) S = 0 ↔
    ∀ (K : Set (EuclideanSpace ℝ (Fin b))) (ν : Measure (EuclideanSpace ℝ (Fin b))) (C : ℝ),
      IsCompact K → IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ K) → 1 ≤ C →
      (∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ)) → ν S = 0 :=
  null_iff an

example (an : AnalyticSet S)
    (h : ∀ (K : Set (EuclideanSpace ℝ (Fin b))) (ν : Measure (EuclideanSpace ℝ (Fin b))) (C : ℝ),
      IsCompact K → IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ K) → 1 ≤ C →
      (∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ)) → ∃ z ∈ K, z ∉ S) :
    hausdorffMeasure (p : ℝ) S = 0 :=
  null_of_point an h
