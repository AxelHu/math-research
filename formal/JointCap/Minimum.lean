import JointCap.SmallPartitions
import JointCap.GridAllScale

/-! The minimum and one-scale formulas, including support entropy, Shannon
entropy and peak entropy. The observations need not be injective. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {q v : ℝ}

theorem grid_uniform_floor (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ D : ℝ, UniformEntropyFloor μ K X δ q w D := by
  exact upper_entropy_floor_of_local ha hp ht hx hK hne hX hμ hq
    (small_local_criterion hK hX.measurableSet hμ hq) hv hd

theorem all_grid_minimum (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 0 ≤ q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      Tendsto (fun n : ℝ => projectedGridEntropy μ P q n / n) atTop (𝓝 d) ∧
      Tendsto (fun n : ℝ => sInf ((fun Q => projectedGridEntropy μ Q q n / n) '' K))
        atTop (𝓝 d) := by
  exact grid_minimum_of_local ha hp ht hx hK hne hX hμ hq
    (small_local_criterion hK hX.measurableSet hμ hq)

/-- One set of constants and stopped laws works simultaneously at all
orders. The minimizing observation is chosen after fixing the order. -/
theorem grid_all_scales (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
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
  exact grid_all_scales_of_local ha hp ht hx hK hne hX hμ
    (fun _ hq => small_local_criterion hK hX.measurableSet hμ hq)

end JointCap
