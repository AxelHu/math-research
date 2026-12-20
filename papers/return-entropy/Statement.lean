import ReturnEntropy

/-! The paper proves the arithmetic and geometric estimates on horizontal
sections. All uses of those estimates below are explicit hypotheses. -/

namespace ReturnEntropy.Statement

open ReturnEntropy MeasureTheory Filter Real

theorem finite_square {p q : ℕ} {σ γ : ℝ}
    (P : Parameters σ γ) (hs : 0 < σ) (hsg : σ ≤ γ) (hg : γ < 1)
    (input : P.polygonEstimates p q) (x : UnitAddCircle)
    (N : ℕ) (hn : 0 < N) (n : ℝ) (large : 1 ≤ n) :
    orbitMean p q N (far n) x ≤
      P.constant * n^σ * orbitMean p q N (fun y => ‖y‖^2) x +
        P.constant * (n/N)^γ :=
  P.square_of_bands hs.le hsg hg input x N hn n large

theorem pass_to_invariance {p q : ℕ} {σ γ C : ℝ} (hg : 0 < γ)
    (input : squareLaw p q σ γ C) (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] (hp : Invariant p μ) (hq : Invariant q μ)
    (n : ℝ) (large : 1 ≤ n) :
    μ.real {x | exp (-n) ≤ ‖x‖} ≤ C * n ^ σ * (∫ x, ‖x‖ ^ 2 ∂μ) :=
  concentration_of_square hg input μ hp hq n large

theorem quantitative_rational_support {p q : ℕ} {σ γ a D : ℝ}
    (P : Parameters σ γ) (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (pos : 2 ≤ p) (hp : Invariant p μ) (hq : Invariant q μ)
    (hs : 0 < σ) (hsg : σ ≤ γ) (hg : γ < 1)
    (input : P.polygonEstimates p q)
    (ha : σ < a) (hd : 0 ≤ D)
    (near : ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ exp d ∧ 1 - ‖coefficient μ k‖ ≤ D * (d : ℝ)^(-a)) :
    (∀ᵐ x ∂μ, x ∈ rationalPoints) ∧
    ∀ᶠ d : ℕ in atTop, μ.real (outsideGrids d) ≤
      tailConstant σ a P.constant D * (d : ℝ)^(σ-a) :=
  P.tail_from_bands pos hp hq hs hsg hg input ha hd near

#print axioms finite_square
#print axioms pass_to_invariance
#print axioms quantitative_rational_support

end ReturnEntropy.Statement
