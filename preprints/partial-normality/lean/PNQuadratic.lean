import PNSum

/-! # Uniformity for independent translations and digit prefixes -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- The estimate is uniform in the prefix length d, the subsequent
digit laws G, the independent summand and all weights of modulus ≤ 1. -/
theorem absolute_bound (p : Pair) (D : Noise p.b) {e : ℝ} (he : 0 < e) :
    ∃ B : ℕ, ∀ (N d : ℕ) (G : ℕ → ℝ → ℝ) (A : ℕ → ℕ → ℝ),
      (∀ l t, G l t ≤ 1) →
      (∀ l t, G l (p.b*t) ≤ D.phi t * G (l+1) t) →
      (∀ i j, A i j ≤ 1) →
      (∀ i j, A i j = A j i) →
      (∀ i j, j < i → A i j ≤ G 0 ((p.gap i j:ℝ) / (p.b:ℝ)^d)) →
      ∑ i ∈ range N, ∑ j ∈ range N, A i j ≤
        (N:ℝ)*(N*e + B + 2*(p.b:ℝ)*d) := by
  obtain ⟨C,J,main⟩ := majorant p D (show 0 < e/3 by positivity)
  refine ⟨2*C+2*J+1,fun N d G A unit loss h1 hs le => ?_⟩
  obtain ⟨s,hsize,out⟩ := main N d
  have small (i : ℕ) (hi : i < N) (hne : i ∉ s) (j : ℕ) (hj : j < i) (hj' : j+J ≤ i) :
      A i j ≤ e/3 :=
    (le i j hj).trans (out i hi hne j hj hj' G unit loss).le
  refine (rectangle A N J s (by positivity) h1 hs small).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  push_cast
  linarith

end Normality
