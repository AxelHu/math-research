import JointCap.GridLower
import JointCap.GridMargin

/-! Pointwise upper dimension gaps imply uniform lower estimates, with
a gain in the exponent, at every real order q ≥ 1. -/

noncomputable section

open MeasureTheory Real Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [MeasurableSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y} {a : Family V}
  {X : Set V} {F : V → Y} {q v w C δ : ℝ}

/-- A single pair of constants works for every observation and every time. -/
def UniformEntropyFloor (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (δ q w C : ℝ) : Prop :=
  ∀ P ∈ K, ∀ F : V → Y, Near X P F δ → ∀ n : ℝ, w * n - C ≤ imageGridEntropy μ F q n

theorem UniformEntropyFloor.lower (h : UniformEntropyFloor μ K X δ q w C)
    (hP : P ∈ K) (hF : Near X P F δ) : (w : EReal) ≤ gridLowerDimension μ F q :=
  liminf_of_linear_bound (f := imageGridEntropy μ F q) C (fun n _ => h P hP F hF n)

theorem UniformEntropyFloor.rate (h : UniformEntropyFloor μ K X δ q w C)
    (hv : v < w) :
    ∀ᶠ n : ℝ in atTop, ∀ P ∈ K, ∀ F : V → Y, Near X P F δ →
      v < imageGridEntropy μ F q n / n := by
  filter_upwards [eventually_gt_atTop 0,
    (entropyGap_rate C).eventually (gt_mem_nhds (sub_pos.mpr hv))] with n hn he P hP F hF
  have hs := (div_lt_iff₀ hn).mp he
  exact (lt_div_iff₀ hn).mpr (by linarith only [hs, h P hP F hF n])

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem upper_entropy_floor (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 ≤ q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ C : ℝ, UniformEntropyFloor μ K X δ q w C := by
  rcases hq.eq_or_lt with rfl | hq'
  · obtain ⟨w, hw, δ, hδ, hs⟩ := upper_shannon_strong_gain ha hp ht hx hK hne hX hμ hv hd
    obtain ⟨α, ⟨C, _, hc⟩, hα⟩ := (hs.and self_mem_nhdsWithin).exists
    have hq' : 1 < 1 + α := lt_add_of_pos_right _ hα
    exact ⟨w, hw, δ, hδ, log C / (1 + α - 1),
      fun _ hP _ hF => hc.shannon_entropy hX hμ hP hF hq'⟩
  · obtain ⟨w, hw, δ, hδ, C, _, hc⟩ :=
      upper_grid_strong_gain ha hp ht hx hK hne hX hμ hq' hv hd
    exact ⟨w, hw, δ, hδ, log C / (q - 1), fun _ hP _ hF => hc.grid_entropy hX hμ hP hF hq'⟩

theorem upper_to_lower (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 ≤ q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0,
      (∀ P ∈ K, ∀ F : V → Y, Near X P F δ → (w : EReal) ≤ gridLowerDimension μ F q) ∧
      (∀ᶠ n : ℝ in atTop, ∀ P ∈ K, ∀ F : V → Y, Near X P F δ →
        v < imageGridEntropy μ F q n / n) := by
  obtain ⟨w, hw, δ, hδ, _, hb⟩ := upper_entropy_floor ha hp ht hx hK hne hX hμ hq hv hd
  exact ⟨w, hw, δ, hδ, fun _ hP _ hF => hb.lower hP hF, hb.rate hw⟩

end JointCap
