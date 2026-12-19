import JointCap.GridSpectrum
import JointCap.GridCeiling
import JointCap.GridMinimumCore

/-! The minimum theorem for the genuine image laws at every finite
order at least one. Compactness and the strict gap are used before
taking any minimum over the observations. -/

noncomputable section

open MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {q : ℝ}

theorem projected_uniform_surplus (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 ≤ q) :
    UniformSurplus K (fun P => projectedGridEntropy μ P q) := by
  intro v hv hd
  obtain ⟨w, hw, δ, hδ, C, hb⟩ :=
    upper_entropy_floor ha hp ht hx hK hne hX hμ hq hv hd
  refine ⟨w, hw, C, ?_⟩
  intro P hP n _
  have hf : Near X P P δ := (near_linear X P).relax (by simpa using hδ.le)
  exact hb P hP P hf n

/-- Both minima are achieved by the same observation. The time-dependent
real infimum is taken before passage to the limit. -/
theorem grid_minimum (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 ≤ q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      Tendsto (fun n : ℝ => projectedGridEntropy μ P q n / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℝ => sInf ((fun Q => projectedGridEntropy μ Q q n / n) '' K))
        atTop (𝓝 d) := by
  have hs := projected_uniform_surplus ha hp ht hx hK hne hX hμ hq
  obtain ⟨d, hd, hd', P, hP, hu, hl, hmin, htP, htK⟩ :=
    minimum_of_uniform_surplus (fun Q => projectedGridEntropy μ Q q) hne
      (fun Q _ n _ => imageGridEntropy_nonneg hX hμ Q.continuous.continuousOn hq n)
      (fun Q _ => gridUpper_le_finrank hX hμ Q hq) hs
  refine ⟨d, hd, hd', P, hP, hu, hl, ?_, htP, htK⟩
  exact fun Q hQ => ⟨hmin Q hQ, (hmin Q hQ).trans (gridLower_le_upper μ Q q)⟩

end JointCap
