import EntropyTangents

/-! Reader checks for Preprint 232. The examples below fix the full
types of the finite second moment, the near-Haar KL estimate and the
measure-theoretic endpoint. No result about the original invariant
circle measures is assumed as an axiom. -/

open EntropyTangents Finset MeasureTheory

section

variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
variable {q J : ℕ} {w : Ω → ℝ}

example {p ℓ h d : ℕ} {ζ : ℂ} (u : Window p q ℓ h d)
    (hr : IsPrimitiveRoot ζ (p ^ depth q d)) (hζ : ‖ζ‖ = 1)
    (a : ℕ → ℕ → Suffix q w S) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hl : ∀ i ∈ range d, Later (a i) J) {D : ℝ}
    (hd : ∀ i ∈ range d, ∑ j ∈ range J, (a i j).cost ≤ D) :
    (∑ x : Ω, w x * ∑ r ∈ range (p ^ depth q d),
      ‖spectrum p q h d J ζ (fun i j => (a i j).value x) r‖^2) ≤
    (p ^ depth q d : ℕ) * ((d:ℝ) *
      (2*(J:ℝ) + 8*((J / d + 1 : ℕ) : ℝ)*D)) :=
  Window.finite_word u hr hζ a hw hn hl hd

end

example {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (f : ι → ℂ)
    {M : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, ((a i * (w i - 1) : ℝ) : ℂ) * f i‖ ≤
      2 * (Real.sqrt (∑ i ∈ s, a i * information (w i)) *
        Real.sqrt (∑ i ∈ s, a i * ‖f i‖ ^ 2)) +
      M * ∑ i ∈ s, a i * information (w i) :=
  weak_bound s a w f ha hw hf

example {p₀ p₁ : ℕ} (hp₀ : 1 < p₀) (hp₁ : 0 < p₁)
    {μ : Measure ℝ} (hs : ∀ᵐ u ∂μ, 0 < u ∧ u ≤ 1)
    (hi : Integrable (fun u => u) μ) (hfirst : ∫ u, u ∂μ = 1)
    (hfin : ∀ η > (0:ℝ), μ (Set.Ioi η) < ⊤)
    (hprice : ∀ η : ℝ, 0 < η → η < 1/4 →
      μ.real (Set.Ioi η) * Real.log p₀ +
        (∫ u, max (u - 2 * η) 0 ∂μ) * Real.log p₁ ≤ Real.log ((p₀:ℝ) * p₁)) :
    μ = Measure.dirac 1 :=
  rare_rigidity hp₀ hp₁ hs hi hfirst hfin hprice

#check Window.spaced
#check Window.capacity
#check Window.center
#check drift_digits
#check entropy_chain
#check convex_cost
#check normalize_remainder
#check active_shift
#check label_persistence
#check label_cap
#check soft_list
#print axioms EntropyTangents.Window.finite_word
#print axioms EntropyTangents.weak_bound
#print axioms EntropyTangents.rare_rigidity
