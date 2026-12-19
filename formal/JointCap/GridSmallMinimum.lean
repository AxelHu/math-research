import JointCap.GridSmallRange
import JointCap.GridSmallFloor
import JointCap.GridOneScale

/-! The minimum and the one-scale formula for lower orders, conditional
only on the two equal-time partition estimates. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {b : ℝ → Family V} {q R H J C d : ℝ}

/-- Equal-time estimates at a common improved slope inferred from
pointwise upper dimensions. -/
def SmallSurplus (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V) (q : ℝ) : Prop :=
  ∀ v ≥ (0 : ℝ), (∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) →
    ∃ w > v, ∃ δ > 0, ∃ T : ℝ, SmallPartitions μ K X δ q w T

/-- A single stopping time and a system of negative-pressure charges
give an equal-time estimate. No gain in the slope is needed here. -/
def SmallChargeCriterion (a : Family V) (μ : Measure V) (K : Set (V →L[ℝ] Y))
    (X : Set V) (R q : ℝ) : Prop :=
  ∀ n ≥ (1 : ℝ), ∀ c : Family V, Family.First a n c → ∀ v ≥ (0 : ℝ),
    StrictCharges c K R n q v → ∃ δ > 0, ∃ T : ℝ, SmallPartitions μ K X δ q v T

theorem SmallPartitions.linear_floor {δ v T : ℝ} (h : SmallPartitions μ K X δ q v T)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hδ : 0 ≤ δ) (hq : q < 1) :
    ∀ P ∈ K, ∀ t : ℝ, 0 < t → v * t - v * T ≤ projectedGridEntropy μ P q t := by
  intro P hP t _
  have hf : Near X P P δ := (near_linear X P).relax (by simpa using hδ)
  exact h.entropy_floor hX hμ hq P hP P hf t

theorem small_minimum_of_partitions (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1)
    (hs : SmallSurplus μ K X q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      Tendsto (fun n : ℝ => projectedGridEntropy μ P q n / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℝ => sInf ((fun Q => projectedGridEntropy μ Q q n / n) '' K))
        atTop (𝓝 d) := by
  have hu : UniformSurplus K (fun P => projectedGridEntropy μ P q) := by
    intro v hv hd
    obtain ⟨w, hw, _, hδ, T, he⟩ := hs v hv hd
    exact ⟨w, hw, w * T, he.linear_floor hX hμ hδ.le hq'⟩
  obtain ⟨d, hd, hd', P, hP, hp, hl, hmin, htP, htK⟩ :=
    minimum_of_uniform_surplus (fun Q => projectedGridEntropy μ Q q) hne
      (fun Q _ n _ => imageGridEntropy_nonneg_all hX hμ Q.continuous.continuousOn hq n)
      (fun Q _ => gridUpper_le_finrank_all hX hμ Q hq) hu
  refine ⟨d, hd, hd', P, hP, hp, hl, ?_, htP, htK⟩
  exact fun Q hQ => ⟨hmin Q hQ, (hmin Q hQ).trans (gridLower_le_upper μ Q q)⟩

theorem StoppedGrids.small_formula (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1) (hd : 0 ≤ d)
    (ht : Tendsto (infEntropyRate K (fun P => projectedGridEntropy μ P q)) atTop (𝓝 d))
    (hf : SmallChargeCriterion a μ K X R q) :
    GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
  apply s.finite_formula ha hp hne hq hd ht
  intro n hn v hv h
  obtain ⟨_, hδ, T, he⟩ := hf n hn (b n) (s.first n hn) v hv h
  exact ⟨v * T, he.linear_floor hX hμ hδ.le hq'⟩

theorem StoppedGrids.small_one_scale (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1)
    (hs : SmallSurplus μ K X q) (hf : SmallChargeCriterion a μ K X R q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
  obtain ⟨d, hd, hd', P, hP, hu, hl, hm, _, htK⟩ :=
    small_minimum_of_partitions hne hX hμ hq hq' hs
  exact ⟨d, hd, hd', P, hP, hu, hl, hm,
    s.small_formula ha hp hne hX hμ hq hq' hd htK hf⟩

end JointCap
