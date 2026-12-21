import TrialitySlices

/-!
Independent statements of the separation estimate and of the density
criterion. The second statement spells out the scale, geometric and
approximation inputs to each increment.
-/

namespace TrialitySliceStatements

open TrialitySlices MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]

/-- The exponent can be any real number above three. -/
example (T : CliffordTrace V R) (P : Roots) {C p : ℝ} (hC : 0 < C) (hp : 3 < p)
    (roth : ∀ t : ℝ, 1 < t → RothFinite P.θ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : ℝ) (A B : V → V), 1 ≤ H →
      ArithmeticPair T P C H A B → ∀ x, c * ‖x‖ ≤ H ^ p * ‖A x - B x‖ := by
  have ht : 1 < (p - 1) / 2 := by linarith
  have h := separation T P hC (zero_le_one.trans ht.le) (roth _ ht)
  rwa [show 2 * ((p - 1) / 2) + 1 = p by ring] at h

/-- The layer criterion with the raw Lipschitz cost of a dyadically rescaled
one-dimensional test kernel. -/
example (ι F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : CliffordTrace V R) (P : Roots) {D C α : ℝ}
    (hC : 0 < C) (hD : D ≤ 6) (hα : 0 < α) (hstrict : α < (2 * D - 11) / 4)
    (roth : ∀ t : ℝ, 1 < t → RothFinite P.θ t) :
    ∃ (p τ c : ℝ) (m : ℕ), 3 < p ∧ 0 < τ ∧ 0 < c ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℕ → ℝ → ℝ) (L M A : ℝ),
      Approximation ν f → 0 ≤ L → 0 ≤ M → 0 ≤ A → (∀ i, f 0 i ≤ M) →
      (∀ n x y, |f n x - f n y| ≤ A * ((2 : ℝ) ^ n) ^ (2 : ℝ) * |x - y|) →
      (∀ (n : ℕ) (B : ℝ), 0 ≤ B → (∀ j ≤ n, ∀ i, f j i ≤ B) → ∀ y,
        ∃ (s : Finset ι) (v : ι → V) (u : ι → F) (ψ : F) (q S : ℝ),
         0 ≤ q ∧ 1 ≤ S ∧ S ^ (1 + 1 / p) = (2 : ℝ) ^ n ∧
         (s.card : ℝ) * q ≤ L * (1 + B) ∧
         (∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫ ≤ L * S / (1 + S * signDist (v i) (v j)) ^ 2) ∧
         (∀ r, S⁻¹ ≤ r → SpatialCover T P s v C ((p - 1) / 2) q (L * (1 + B))
           ((D - 1) / p) c r) ∧
         ‖ψ‖ ≤ L * S ^ ((1 + τ) * (6 - D) / 2) ∧
         |f (n + 1) y - f n y - ⟪∑ i ∈ s, q • u i, ψ⟫| ≤
            L * (1 + B) * S ^ (1 - m * τ)) →
      ∃ (g : ℝ → ℝ) (K B : ℝ), Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ K) ∧
        ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
        (∀ x y, |g x - g y| ≤ B * |x - y| ^ (α / (2 + α))) := by
  obtain ⟨p, τ, c, m, hp, hτ, hc, h⟩ := density_of_layers ι F T P hC hD hα hstrict roth
  refine ⟨p, τ, c, m, hp, hτ, hc, ?_⟩
  intro ν hν f L M A W hL hM hA hstart hlip hinc
  exact h ν f L M A 2 W hL hM hA (by norm_num) hstart hlip hinc

end TrialitySliceStatements
