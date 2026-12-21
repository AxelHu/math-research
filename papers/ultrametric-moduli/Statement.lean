import UltrametricModuli

/-! Restate the bound with the modulus, scale and disjoint dilation
input exposed. A divergent real series is handled separately. -/

namespace UltrametricModuliStatements

open UltrametricModuli MeasureTheory Real

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (A : Set X) (ρ : X → X → ℝ) (ω : ℝ ≃o ℝ) (D : ℝ) (N : ℕ → ℕ)

example (hA : IsCompact A) (hω : ω 0 = 0) (hD : 0 < D) (hN : Monotone N)
    (hsymm : ∀ x ∈ A, ∀ y ∈ A, ρ x y = ρ y x)
    (htri : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ρ x z ≤ max (ρ x y) (ρ y z))
    (hdom : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ρ x y)
    (hmod : ∀ x ∈ A, ∀ y ∈ A, ρ x y ≤ D * ω (dist x y))
    (hdil : ∀ (n : ℕ) (C : Set X), IsCompact C → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ scale n / 16) →
      ∃ f : X → X,
        (∀ x ∈ tube C (radius ω D (n+1)),
            dist (f x) x ≤ radius ω D n - radius ω D (n+1)) ∧
        MeasurableSet (f '' tube C (radius ω D (n+1))) ∧
        (1 + (radius ω D n - radius ω D (n+1)) / scale n) ^ N n *
          μ.real (tube C (radius ω D (n+1))) ≤ μ.real (f '' tube C (radius ω D (n+1))))
    (ha : 0 < μ.real A) :
    Summable (fun n => (N n : ℝ) *
      min 1 (ω.symm (scale n / (16 * D)) / scale n)) ∧
    μ.real A ≤ exp (-(∑' n, (N n : ℝ) *
      min 1 (ω.symm (scale n / (16 * D)) / scale n)) / 256) :=
  expansion_obstruction hA ⟨hsymm, htri, hdom, hmod⟩ hω hD hN hdil ha

example (hA : IsCompact A) (hc : Control A ρ ω D)
    (hω : ω 0 = 0) (hD : 0 < D) (hN : Monotone N) (hdil : LocalDilation μ N ω D)
    (hdiv : ¬Summable (fun n => (N n : ℝ) *
      min 1 (ω.symm (scale n / (16 * D)) / scale n))) :
    μ A = 0 :=
  null_of_divergence hA hc hω hD hN hdil hdiv

end UltrametricModuliStatements
