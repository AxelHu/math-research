import DerivativeDecay

/-!
The conditional high-frequency estimate and independent uses of
the algebraic, geometric and Fourier parts of Preprint 292.
-/

open DerivativeDecay MeasureTheory Filter
open scoped Topology RealInnerProductSpace

noncomputable section

section Transfer

open DerivativeDecay.Block

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Block X J E} {s : Scale X} {A L B G R u p c ε ρ a Ω σ t q : ℝ}
  {Y K V : Type*} [Fintype Y] [Fintype K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N d j : ℕ} {D : X → ℝ} {F : X → E}

example
    (P₀ : T.Stationary μ) (Z : Tree μ s q ρ a Ω)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hΩ : σ ≤ Ω) (hd' : ρ ^ d ≤ q)
    (hB : 0 < B) (hR : 0 ≤ R) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hp' : ∀ x i, p ≤ T.p x i)
    (hb : (Fintype.card K : ℝ) *
      (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2 < 1 / 4)
    (W : (T.words (N + 1)).Regular s A L (u ^ 2))
    (hj : (4 + 6 * (L + 3)) * (ρ ^ j * σ) ≤ jensenLoss p u (N + 1) / 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ht' : t ≤ jensenLoss p u (N + 1) / 2)
    (ht'' : t ≤ a ^ j * (a * σ))
    (tests : ∀ z i, Z.rad z i ∈ Set.Icc (a * σ) σ →
      ∃ U : (T.words (N + 1)).LinearTests (Z.cyl z i) Y K V B (G * B / u),
        Nonempty (Charts U (R * B ^ 2)) ∧ ∀ y, ‖U.displacement y‖ ≤ u / B)
    (hc : 0 < c) (hD : ∀ x, D x ∈ Set.Icc c 1)
    (hd : ∀ x y, s.d x y ≤ 1 → |D x - D y| ≤ L * s.d x y)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hf : ∀ x y, s.d x y ≤ 1 → ‖F x - F y‖ ≤ L * s.d x y)
    (n l : ℕ)
    (hw : ∀ x y (v : Fin n → J) j,
      |(T.words l).p ((T.words n).pre v y) j - (T.words l).p ((T.words n).pre v x) j| ≤
        ε * (T.words l).p ((T.words n).pre v x) j)
    (hv : ∀ x y (v : Fin n → J) j,
      |D ((T.words l).pre j ((T.words n).pre v y)) -
        D ((T.words l).pre j ((T.words n).pre v x))| ≤ ε)
    (x y : X) :
    ‖((T.words (n + l)).average D y)⁻¹ •
      T.coupled.twist^[n + l] (terminal D F) (x,y)‖ ≤
      (Real.sqrt ((1 + A) ^ 2 * (1 - q ^ j * (t / 25)) ^ (l / (N + 1)) / (ρ * σ / Ω) ^ d) +
        2 * ε) / c ∧
    1 - q ^ j * (t / 25) ∈ Set.Ico (0 : ℝ) 1 :=
  Block.high_frequency P₀ Z hσ hΩ hd' hB hR hu hp hp' hb W hj ht ht' ht'' tests
    hc hD hd hF hf n l hw hv x y

example (n : ℕ) : (T.words n).twist = T.twist^[n] :=
  T.words_twist n

example {S : K → E →ₗ[ℝ] E} {τ r : ℝ} (h : Casimir S τ r) (x : E) :
    (|τ| + r) ^ 2 * ‖x‖ ^ 2 ≤ ∑ i, ‖(2 : ℝ) • S i x‖ ^ 2 :=
  h.energy x

example (g : E) (Ψ : E → E → E) (hs : ∀ v w, Ψ v w = Ψ w v)
    (hm : ∀ v w y, ⟪Ψ v w, y⟫ + ⟪w, Ψ v y⟫ = 2 * ⟪g, v⟫ * ⟪w, y⟫)
    (v w : E) : Ψ v w = ⟪g, v⟫ • w + ⟪g, w⟫ • v - ⟪v, w⟫ • g :=
  Differential.eq_Z_of_symmetric_metric g Ψ hs hm v w

example (d C r : ℝ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      d * (C * (4 * u + 20 * u * (1 + u ^ 2) + r * u)) ^ 2 < 1 / 4 :=
  choose_radius d C r

end Transfer

section Fourier

example {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (s : Finset I)
    (p : I → ℝ) (A : J → ℝ) (v : I → ℂ) (g : I → J) {δ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i ≤ 1)
    (hcell : ∀ j, (∑ i ∈ s with g i = j, p i) ≤ δ)
    (hamp : ∀ i ∈ s, ‖v i‖ ≤ A (g i)) :
    ‖∑ i ∈ s, p i • v i‖ ^ 2 ≤ δ * ∑ j, A j ^ 2 :=
  GridEnergy.stopped_norm_sum_sq_le s hp hmass hcell hamp

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (h : Measurable f)
    (hd : Tendsto (fun n : ℕ => ∫ x, Complex.exp ((n : ℂ) * ((f x : ℂ) * Complex.I)) ∂μ)
      atTop (𝓝 0)) (t : ℝ) : μ {x | f x = t} = 0 :=
  Atoms.levelSet_null_of_fourier_tendsto μ f h hd t

end Fourier

end
