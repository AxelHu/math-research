import DerivativeDecay.Constants

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} {I : Type*} [Fintype I]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} {m b t a η : ℝ}

variable {P : Partition μ I} {B G R u p c ε : ℝ}
  {Y K V : Type*} [Fintype Y] [Fintype K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : ℕ} {D : X → ℝ}

/-- A conditional transfer bound with unrelated starting tails. The
normalizer and all word weights are computed from the one-step block.
The error ε bounds two relative-tail comparisons after the first n letters.
The oscillatory length l is entirely arbitrary. -/
theorem conditional_derivative_decay [IsProbabilityMeasure μ]
    (P₀ : T.Stationary μ)
    (hB : 0 < B) (hR : 0 ≤ R) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hp' : ∀ x j, p ≤ T.p x j)
    (hb : (Fintype.card K : ℝ) *
      (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2 < 1 / 4)
    (W : (T.words (N + 1)).Regular s A L (u ^ 2))
    (S : Stopping s P L (jensenLoss p u (N + 1)) m b t)
    (data : ∀ i, (T.words (N + 1)).LinearTests (P.cell i) Y K V B (G * B / u))
    (charts : ∀ i, Charts (data i) (R * B ^ 2))
    (hsize : ∀ i y, ‖(data i).displacement y‖ ≤ u / B)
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
      (Real.sqrt ((1 + A) ^ 2 * (1 - b * (t / 25)) ^ (l / (N + 1)) / m) +
        2 * ε) / c ∧
    1 - b * (t / 25) ∈ Set.Ico (0 : ℝ) 1 := by
  have hη := jensenLoss_range hp hu (N + 1)
  have test := linear_test (sq_nonneg u) (sq_nonneg u) ⟨hη.1.le, hη.2⟩
    (T.word_loss hp.1 hp' u (N + 1)) data charts (by positivity)
    (mul_nonneg hR (sq_nonneg u)) (fun i y =>
      step_budget hR hB (norm_nonneg _) (hsize i y)) (radius_budget hu.1 hB hb)
  have hD' (z : X) : D z ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.le.trans (hD z).1, (hD z).2⟩
  have hm := terminal_decay P₀ W S test hD' hd hF hf l
  refine ⟨T.conditional_bound hc (fun z => (hD z).1) hF hm ?_ x y, S.rate⟩
  intro a d v
  exact (T.words l).compare_mass hD' _ _ (hw a d v) (hv a d v)


end Block

end
end DerivativeDecay
