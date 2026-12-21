import CriticalAbsorption

/-!
The confinement statement uses a genuine finite product law.
The deterministic statements have no probability hypotheses.
The last two examples state the separate hypotheses still needed
to apply the result on a branching tree.
-/

namespace CriticalAbsorptionStatements

open CriticalAbsorption CriticalAbsorption.Hierarchy
open Real MeasureTheory Filter Set

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A positive fourth-order gain is retained without a fourth moment. -/
example (D : Centered μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (k : ℝ), 0 < k → k ≤ δ →
      ∀ G : Mark μ, G.cost ≤ k^2 * D.variance / 1000000 →
      ∀ (n : ℕ) (y : ℝ), y ∈ Icc (π/4) (3*π/4) →
        exp (-2 + n * (-(k^2 * D.variance) / 2 + k^2 * D.fourth k / 256 -
          641 * G.cost - C*k^4)) / 2 ≤
        ∫ w, D.pathWeight k G n y w ∂Measure.pi (fun _ : Fin n ↦ μ) :=
  D.middle_half

example (D : Centered μ)
    {H : Ω → ℝ} (hm : Measurable H) (hn : ∀ z, 0 ≤ H z)
    {p α : ℝ} (hp : 0 < p) (ha : 2 < α*p)
    (hi : Integrable (fun z ↦ H z ^ p) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W in atTop, ∀ (n : ℕ) (y : ℝ), y ∈ Icc (π/4) (3*π/4) →
      exp (-2 + n * (-((π/W)^2 * D.variance) / 2 +
        (π/W)^2 * D.fourth (π/W) / 256 -
        641 * ((∫ z, H z ^ p ∂μ) / W^(α*p)) - C*(π/W)^4)) / 2 ≤
      D.corridor (π/W) (cutoff hm (W^α)) n y :=
  D.hard_confinement hm hn hp ha hi

example (r : ℕ) (θ : ℝ) :
    ∀ᶠ x in atTop, 2 * deriv (nearProfile r θ) x + nearProfile r θ x ^ 2 =
      -potential r x - (1-θ^2) * speed (r+1) x ^ 2 -
        2 * θ * speed (r+1) x * speed (r+2) x + 3 * speed (r+2) x ^ 2 :=
  profile_identity r θ

example (r : ℕ) {κ : ℝ} (hκ : 0 < κ) (y : ℝ → ℝ) :
    ¬ ∀ᶠ x in atTop, DifferentiableAt ℝ y x ∧
      2 * deriv y x + y x^2 ≤ -potential r x - κ * speed r x^2 :=
  no_global_solution r hκ y

example (r : ℕ) (I : ℝ → ℝ)
    (hI : ∀ᶠ x in atTop, HasDerivAt I (radius x / (6*(1+drift (r+1) x)^2)) x)
    {h α : ℝ} (hh : 0 < h) (ha : α < 1) (K : ℝ) :
    Summable (fun n : ℕ ↦
      let x := log n
      exp (-h * (radius x * (3/2 * (1 - potential r x) - (1 + drift (r+1) x)) - I x) +
        K * radius x / x^4 + K * exp (α*x/3))) :=
  budget_summable r I hI hh ha K

variable {W : ℕ → Ω → ℝ} {a : ℕ → ℝ}

example (H : GenerationLaw μ ν W a)
    (hn : ∀ n, 0 ≤ a n) (ha : Summable a)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Antitone A)
    (hW : ∀ n, ∀ᵐ ω ∂μ, ω ∉ A n → W n ω = 0) :
    1 / (1 + ∑' i, a i) ≤ μ.real (⋂ n, A n) :=
  H.survival hn ha A hA hd hW

example (H : GenerationLaw μ ν W a)
    (hn : ∀ n, 0 ≤ a n)
    (r : ℕ) (I : ℝ → ℝ) (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x)
    {h α : ℝ} (hh : 0 < h) (ha : α < 1) (K : ℝ)
    (hb : ∀ᶠ n in atTop, a n ≤ budget r I h K α (n+1))
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Antitone A)
    (hW : ∀ n, ∀ᵐ ω ∂μ, ω ∉ A n → W n ω = 0) :
    0 < μ (⋂ n, A n) :=
  H.survival_of_budget hn r I hI hh ha K hb A hA hd hW

end CriticalAbsorptionStatements
