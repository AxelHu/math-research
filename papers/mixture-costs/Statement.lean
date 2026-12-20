import MixtureCosts

open Finset MeasureTheory Set Real MixtureCosts

#print MixtureCosts.kernel
#print MixtureCosts.before
#print MixtureCosts.correction
#print MixtureCosts.profile
#check MixtureCosts.three_directions
#check MixtureCosts.cover
#check MixtureCosts.average_profile

example {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u A B : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ A * (∫ x, kernel u x ∂μ) * exp (u * y))
    (scale : 1 ≤ B * (∫ x, kernel u x ∂μ)) {w h a : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1) (v : ℝ)
    (bound : ∀ i, a i ≤ w i * exp (h i - v)) :
    1 ≤ ∑ i, a i * (∫ x, profile u A B w h i (v - x) ∂μ) :=
  corrected_average hu hu1 hA hB tail scale hw hw1 ha ha1 v bound
