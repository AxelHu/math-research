import SpectralSampling

/-! Main verified statements of Preprint 276. -/

open MeasureTheory SpectralSampling

example {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MeasurePreserving twice μ μ)
    (hs : Summable (bestSquared μ)) :
    ∀ᵐ x ∂μ, ∃ a : ℚ, x = (a:ℝ) :=
  best_squared_atomic h hs

example {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MeasurePreserving twice μ μ)
    (hs : Summable (bestSquared μ)) (J : ℕ) :
    μ (beyond J) ≤ ENNReal.ofReal (18 * ∑' i : ℕ, dyadicBest μ (i+J)) :=
  best_squared_mass h hs J

example {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Ergodic twice μ) {J : ℕ}
    (ht : ∀ j ≥ J, dyadicBest μ j < 1/18) :
    ∃ r, 0 < r ∧ r ≤ periodBudget (2^J) ∧ oneOrbit μ r :=
  dyadic_one_orbit h ht

example {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Ergodic twice μ) {M : ℕ} (hM : 0 < M)
    {ε : ℝ} (he : 0 < ε) (ht : ∀ m ≥ M, (m:ℝ)*bestSquared μ m < 1/16-ε) :
    ∃ r, 0 < r ∧ oneOrbit μ r :=
  integer_one_orbit h hM he ht

example {err loss paid : ℕ → ℝ} (s : ∀ j, Experiment (2^j))
    {n : ℕ} (hn : 0 < n) {H : ℝ}
    (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1) (ha : Antitone err)
    (hl : ∀ j, loss j ∈ Set.Icc (0 : ℝ) 1) (hp : paid 0 = 0)
    (hfirst : ∀ j, (s j).firstMoment ≤ 6*loss j)
    (hbias : ∀ j, (s j).squaredBias ≤ loss j/32)
    (hupdate : ∀ j, loss (j+1) ≤ err (2^j) + (s j).risk)
    (hcost : ∀ j, paid (j+1) ≤ paid j + (s j).cost)
    (hdecode : ∀ j, H ≤ paid j + 4 + 16*n*phi (loss j)) :
    H ≤ 65536*(1 + charge err n) :=
  sampling_to_blocks s hn he ha hl hp hfirst hbias hupdate hcost hdecode

#print axioms SpectralSampling.best_squared_atomic
#print axioms SpectralSampling.best_squared_mass
#print axioms SpectralSampling.dictionary_atomic
#print axioms SpectralSampling.Waves.summable_errors_atomic
#print axioms SpectralSampling.Waves.packet_obstruction
#print axioms SpectralSampling.Waves.packet_return
#print axioms SpectralSampling.dyadic_one_orbit
#print axioms SpectralSampling.integer_one_orbit
#print axioms SpectralSampling.shared_sampling
#print axioms SpectralSampling.sampling_to_blocks
