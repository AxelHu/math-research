import PeakFlat

/-! Exact limiting expressions from the stated analytic estimates.
These statements do not posit a formal self-similar model or claim the
moment, renewal and concentration estimates as machine-checked. -/

open Filter Topology Real
open PeakFlat.Rates

noncomputable section
namespace PeakFlatRateStatement

theorem spectrum (a : ℝ → ℝ) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (nonnegA : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0≤a δ)
    (upper : ∀ t : ℝ, θ<t → t<1 → ∃ (C D : ℝ) (m₀ : ℕ), 0≤C ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ m : ℕ, m₀≤m →
        a δ ≤ 2*(m:ℝ)*δ + C*t^(2*m) + D*δ)
    (lower : ∀ t : ℝ, 0<t → t<θ → ∃ b D : ℝ, 0<b ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (δ/log (1/t))*log (b*log (1/t)/δ) - D*δ ≤ a δ) :
    Tendsto (fun δ => a δ/(δ*log (1/δ))) (𝓝[>] 0) (𝓝 (1/log (1/θ))) := by
  simp only [one_div,log_inv]
  exact spectrum_rate_of_bounds a hθ h₁ nonnegA upper (by simpa only [one_div,log_inv,loss] using lower)

theorem finite_dimension_rate (deficit : ℕ → ℝ) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (nonnegA : ∀ᶠ m : ℕ in atTop, 0≤deficit m)
    (upper : ∀ t : ℝ, θ<t → t<1 → ∃ C : ℝ, 0<C ∧
      ∀ᶠ m : ℕ in atTop, deficit m≤ C*t^(2*m))
    (lower : 0<θ → ∃ c : ℝ, 0<c ∧
      ∀ᶠ m : ℕ in atTop, c*θ^(2*m)/(m:ℝ)≤deficit m) :
    Tendsto (fun m : ℕ => (deficit m)^(1/(m:ℝ))) atTop (𝓝 (θ^2)) := by
  simpa only [one_div] using nth_deficit_rate_of_bounds deficit hθ h₁ (by decide : (2:ℕ)≠0) nonnegA upper lower

theorem maximum_cell_rate (deficit : ℕ → ℝ) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (nonnegA : ∀ᶠ m : ℕ in atTop, 0≤deficit m)
    (upper : ∀ t : ℝ, θ<t → t<1 → ∃ C : ℝ, 0<C ∧
      ∀ᶠ m : ℕ in atTop, deficit m≤ C*t^m)
    (lower : 0<θ → ∃ c : ℝ, 0<c ∧ ∀ᶠ m : ℕ in atTop, c*θ^m/(m:ℝ)≤deficit m) :
    Tendsto (fun m : ℕ => (deficit m)^(1/(m:ℝ))) atTop (𝓝 θ) := by
  simpa only [one_div,pow_one] using nth_deficit_rate_of_bounds deficit hθ h₁ (by decide : (1:ℕ)≠0)
    nonnegA (by simpa only [one_mul] using upper) (by simpa only [one_mul] using lower)

#print axioms spectrum
#print axioms finite_dimension_rate
#print axioms maximum_cell_rate

end PeakFlatRateStatement
