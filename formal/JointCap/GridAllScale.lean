import JointCap.GridSmallBridge
import JointCap.GridPeakScale

/-! One stopping scheme for the complete order interval, under the
local reverse partition criterion for orders strictly below one. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {q v : ℝ}

theorem upper_entropy_floor_of_local (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 0 ≤ q) (hs : q < 1 → SmallLocalCriterion μ K X q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ D : ℝ, UniformEntropyFloor μ K X δ q w D := by
  rcases lt_or_ge q 1 with h | h
  · exact (hs h).entropy_floor ha hp ht hx hK hne hX hμ hq h hv hd
  · exact upper_entropy_floor ha hp ht hx hK hne hX hμ h hv hd

theorem grid_minimum_of_local (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 0 ≤ q) (hs : q < 1 → SmallLocalCriterion μ K X q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      Tendsto (fun n : ℝ => projectedGridEntropy μ P q n / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℝ => sInf ((fun Q => projectedGridEntropy μ Q q n / n) '' K))
        atTop (𝓝 d) := by
  rcases lt_or_ge q 1 with h | h
  · exact small_minimum_of_partitions hne hX hμ hq h
      ((hs h).surplus ha hp ht hx hK hne hX hμ hq h)
  · exact grid_minimum ha hp ht hx hK hne hX hμ h

/-- All real orders and the infinite endpoint use one family of first
crossings and one pair of entropy costs. Each order has its own
minimizing observation. -/
theorem grid_all_scales_of_local (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hs : ∀ q ≥ (0 : ℝ), q < 1 → SmallLocalCriterion μ K X q) :
    ∃ R H J C : ℝ, ∃ b : ℝ → Family V, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧ 0 < J ∧ StoppedGrids a μ K R H J C b ∧
      (∀ q ≥ (0 : ℝ), ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
        gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
        (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
          (d : EReal) ≤ gridUpperDimension μ Q q) ∧
        GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q)) ∧
      (∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
        gridUpperMinDimension μ P = d ∧ gridLowerMinDimension μ P = d ∧
        (∀ Q ∈ K, (d : EReal) ≤ gridLowerMinDimension μ Q ∧
          (d : EReal) ≤ gridUpperMinDimension μ Q) ∧
        GridScaleFormula K H (log J) d (stoppedMinEntropy b) (peakRootScore b R)) := by
  obtain ⟨R, H, J, C, b, hR, hr, hH, hJ, s, hf⟩ := grid_one_scale ha hp ht hx hK hne hX hμ
  refine ⟨R, H, J, C, b, hR, hr, hH, hJ, s, ?_,
    s.peak_one_scale ha hp ht hx hr hK hne hX hμ⟩
  intro q hq
  rcases lt_or_ge q 1 with h | h
  · exact s.small_one_scale_of_local ha hp ht hx (zero_lt_one.trans_le hR) hr hK hne hX hμ
      hq h (hs q hq h)
  · exact hf q h

end JointCap
