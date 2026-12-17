import OrbitImages

/-! Selected theorems only. The entropy dimension theorem is not formalized here. -/

namespace OrbitImagesChecks
open Module MeasureTheory OrbitImages

theorem one_plane {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : ι → E →ₗ[ℝ] F) (δ : ℕ → ℝ) (p R : ℝ)
    (hδ : 0 ≤ δ 0) (hm : Monotone δ)
    (hstep : ∀ n, (R+2) * δ n ≤ δ (n+1))
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ U : Submodule ℝ E,
      let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
      p^(finrank ℝ E) ≤ μ.real A ∧
      ∀ (J : Type) [Fintype J], Fintype.card J * p < 1 →
      ∀ y : J → E, (∀ j, ‖y j‖ ≤ R) →
      ∃ i ∈ A, ∀ j, ‖P i (y j)‖ ≤ δ 0 → ∃ u ∈ U, ‖y j - u‖ < 1 :=
  joint_focus μ P δ p R hδ hm hstep hp hp'

section
variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (a : ℕ → V →ₗ[ℝ] E) (U : Submodule ℝ V)

theorem read_row (j : ℕ) :
    ∃ u : (V ⧸ U) →ₗ[ℝ] (E ⧸ pivot a U j),
    ∀ x : V, (∀ i < j, a i x = 0) → u (U.mkQ x) = (pivot a U j).mkQ (a j x) :=
  pivot_recovery a U j

theorem rank_budget [FiniteDimensional ℝ V] (m : ℕ)
    (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0) :
    ∑ j ∈ Finset.range m, finrank ℝ (pivot a U j) = finrank ℝ U :=
  pivot_sum a U m h

theorem uniform_gap [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (m : ℕ) (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0)
    (hU : U ≠ ⊥) (row : ℕ → ℝ) (price rate err gap : ℝ)
    (hm : err < gap) (hl : ∑ j ∈ Finset.range m, row j - err ≤ price)
    (hw : ∀ j < m, rate ≤ row j + finrank ℝ (pivot a U j))
    (hs : ∀ j < m, pivot a U j ≠ ⊥ →
      rate + gap ≤ row j + finrank ℝ (pivot a U j)) :
    m * rate < price + finrank ℝ U :=
  strict_lift a U m h hU row price rate err gap hm hl hw hs

end

theorem specialize {X T : Type*} [Finite T]
    (c : ℚ →+* ℝ) (v : X → T → ℝ) (A : Set (MvPolynomial T ℚ)) (score : X → ℝ)
    (h : ∀ x y, (∀ p ∈ A, MvPolynomial.eval₂ c (v x) p = 0 →
      MvPolynomial.eval₂ c (v y) p = 0) → score y ≤ score x) :
    (Set.range score).Countable ∧
    ∀ s : ℝ, ∃ Z : Set (Finset (MvPolynomial T ℚ)), Z.Countable ∧
      (∀ J ∈ Z, (↑J : Set (MvPolynomial T ℚ)) ⊆ A) ∧
      {x | score x ≤ s} = ⋃ J ∈ Z, {x | ∀ p ∈ J, MvPolynomial.eval₂ c (v x) p = 0} :=
  polynomial_conclusions c v A score h

end OrbitImagesChecks
