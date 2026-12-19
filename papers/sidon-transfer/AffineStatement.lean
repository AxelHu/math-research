import SidonTransfer
open Filter MeasureTheory SidonTransfer
open scoped ENNReal

/-!
Independent user-facing statement: for arbitrary finite sets of integers at
each scale and arbitrary measurable target subsets of the circle, there are
two common parameters with at least half the expected count at all
sufficiently large scales of sufficiently large expectation.
-/
open Classical in
example (U : ℕ → Finset ℤ) (I : ℕ → Set (AddCircle (1:ℝ)))
    (hI : ∀ n, MeasurableSet (I n)) :
    ∃ θ φ : AddCircle (1:ℝ), ∀ᶠ (n : ℕ) in atTop,
      ((n:ℝ)+1)^2 ≤ (U n).card * AddCircle.haarAddCircle.real (I n) →
      (U n).card * AddCircle.haarAddCircle.real (I n) / 2 ≤
        (((U n).filter (fun k => k • θ + φ ∈ I n)).card : ℝ) := by
  classical
  obtain ⟨⟨θ,φ⟩,h⟩ := Affine.large_scales U I hI
  exact ⟨θ,φ,h⟩
