import JointCap.GridAllScale
import JointCap.GridScaleAccuracy

/-! Uniform finite-time error bounds for an interval of real orders
and its peak endpoint. The bound with one anchor observation requires
no reverse partition estimate. The sharper constants use the
one-scale theorem. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {b : ℝ → Family V} {R H J C q₀ q d : ℝ}

/-- One cap and one pair of error constants for all orders in
the interval, including infinity. -/
def GridOrderAccuracy (μ : Measure V) (K : Set (V →L[ℝ] Y)) (b : ℝ → Family V)
    (R H J C q₀ D : ℝ) : Prop :=
  (∀ q ≥ q₀, ScaleAccuracy K (fun P => projectedGridEntropy μ P q)
    (stoppedEntropy b q) (rootScore b R q) H (log J) C D) ∧
  ScaleAccuracy K (projectedMinEntropy μ) (stoppedMinEntropy b) (peakRootScore b R)
    H (log J) C D

theorem StoppedGrids.uniform_accuracy (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ B ≥ (0 : ℝ), GridOrderAccuracy μ K b R H J C 0 ((Module.finrank ℝ Y : ℝ) + B) := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨B, hb⟩ := imageGrid_log_card_bound hX hμ P.continuous.continuousOn
  refine ⟨|B + C|, abs_nonneg _, ?_, ?_⟩
  · intro q hq
    apply (s.finite hp hq).anchor_accuracy hP B
    intro n hn
    exact ((image_histogram hX hμ P.continuous.continuousOn n).entropy_le_log_card_all hq).trans
      (hb n (zero_le_one.trans hn))
  · apply (s.peak hp).anchor_accuracy hP B
    intro n hn
    exact (image_histogram hX hμ P.continuous.continuousOn n).min_bounds.2.trans
      (hb n (zero_le_one.trans hn))

theorem StoppedGrids.finite_accuracy (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 0 ≤ q)
    (hf : GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q)) :
    ScaleAccuracy K (fun P => projectedGridEntropy μ P q)
      (stoppedEntropy b q) (rootScore b R q) H (log J) C d := by
  obtain ⟨_, _, h, _⟩ := s.uniform_accuracy hp hne hX hμ
  exact (s.finite hp hq).dimension_accuracy hne (h q hq) hf.2.1

theorem StoppedGrids.peak_accuracy (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hf : GridScaleFormula K H (log J) d (stoppedMinEntropy b) (peakRootScore b R)) :
    ScaleAccuracy K (projectedMinEntropy μ) (stoppedMinEntropy b) (peakRootScore b R)
      H (log J) C d := by
  obtain ⟨_, _, _, h⟩ := s.uniform_accuracy hp hne hX hμ
  exact (s.peak hp).dimension_accuracy hne h hf.2.1

theorem StoppedGrids.rank_accuracy (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq₀ : 0 ≤ q₀) (hs : ∀ q ≥ q₀, q < 1 → SmallLocalCriterion μ K X q) :
    GridOrderAccuracy μ K b R H J C q₀ (Module.finrank ℝ Y : ℝ) := by
  constructor
  · intro q hq
    have hq' := hq₀.trans hq
    obtain ⟨d, hd, hd', _, _, _, _, _, _, hlim⟩ :=
      grid_minimum_of_local ha hp ht hx hK hne hX hμ hq' (hs q hq)
    have hf : GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) := by
      rcases lt_or_ge q 1 with h | h
      · exact s.small_formula ha hp hne hX hμ hq' h hd hlim
          ((hs q hq h).charges ha hp hx hR hr s.time s.duration h)
      · exact s.one_scale ha hp hx hr hK hne hX hμ h hd hlim
    exact (s.finite hp hq').raise_cap hne (s.finite_accuracy hp hne hX hμ hq' hf) hd'
  · obtain ⟨_, _, hd, _, _, _, _, _, hf⟩ :=
      s.peak_one_scale ha hp ht hx hr hK hne hX hμ
    exact (s.peak hp).raise_cap hne (s.peak_accuracy hp hne hX hμ hf) hd

theorem StoppedGrids.high_accuracy (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    GridOrderAccuracy μ K b R H J C 1 (Module.finrank ℝ Y : ℝ) :=
  s.rank_accuracy ha hp ht hx hR hr hK hne hX hμ zero_le_one
    (fun _ hq h => False.elim (h.not_ge hq))

end JointCap
