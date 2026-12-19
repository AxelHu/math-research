import JointCap.GridScaleResidual
import JointCap.GridOrderAccuracy

/-! The same finite-time estimates hold after restriction to any
nonempty subfamily, with one constant even for single observations.
The subfamily need not be compact or dynamically invariant. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {b : ℝ → Family V} {R H J C : ℝ}

theorem common_imageGrid_log_card_bound (hK : IsCompact K)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ B : ℝ, ∀ P ∈ K, ∀ n ≥ (0 : ℝ),
      log (occupiedLabels (cellProbability (μ.map P) (imageGrid Y n))).card ≤
        (Module.finrank ℝ Y : ℝ) * n + B := by
  let g := fun p : (V →L[ℝ] Y) × V => targetChart Y (p.1 p.2)
  let d := Module.finrank ℝ Y
  let c := cubeSide d
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨r, hr⟩ := Metric.isBounded_iff.mp ((hK.prod hX).image hg).isBounded
  let B := max r 0
  refine ⟨d * log (B / c + 2), ?_⟩
  intro P hP n hn
  let m := cellProbability (μ.map P) (imageGrid Y n)
  have hd : ∀ y ∈ g '' (K ×ˢ X), ∀ z ∈ g '' (K ×ˢ X),
      dist y z ≤ B * exp n * exp (-n) := by
    intro y hy z hz
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    exact (hr hy hz).trans (le_max_left _ _)
  obtain ⟨hf, hs⟩ := cubeLabel_count (cubeSide_pos d) 0 hd
  rw [Fintype.card_fin] at hs
  have hm := image_histogram hX hμ P.continuous.continuousOn n
  have hsub : (occupiedLabels m : Set _) ⊆ cubeLabel c n 0 '' (g '' (K ×ˢ X)) := by
    intro z hz
    have hp : 0 < m z := (hm.mem z).mp hz
    have he := (gridPiece_measure hX.measurableSet hμ P.continuous.continuousOn n z).2
    have ho : (gridPiece X P n z).Nonempty := by
      by_contra! ha
      rw [ha, measureReal_empty] at he
      exact hp.ne he
    obtain ⟨x, hx, heq⟩ := ho
    exact ⟨g (P, x), ⟨(P, x), ⟨hP, hx⟩, rfl⟩, heq⟩
  have hcard := (Set.ncard_le_ncard hsub hf).trans hs
  rw [Set.ncard_coe_finset] at hcard
  exact (log_le_log hm.card_pos (Nat.cast_le.mpr hcard)).trans
    (log_cubeCount_bound (le_max_right _ _) (cubeSide_pos d) hn d)

theorem StoppedGrids.subfamily_accuracy (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hK : IsCompact K) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ B ≥ (0 : ℝ), ∀ S ⊆ K, S.Nonempty →
      GridOrderAccuracy μ S b R H J C 0 ((Module.finrank ℝ Y : ℝ) + B) := by
  obtain ⟨B, hb⟩ := common_imageGrid_log_card_bound hK hX hμ
  refine ⟨|B + C|, abs_nonneg _, ?_⟩
  intro S hs hne
  obtain ⟨P, hP⟩ := hne
  constructor
  · intro q hq
    apply ((s.finite hp hq).restrict hs).anchor_accuracy hP B
    intro n hn
    exact ((image_histogram hX hμ P.continuous.continuousOn n).entropy_le_log_card_all hq).trans
      (hb P (hs hP) n (zero_le_one.trans hn))
  · apply ((s.peak hp).restrict hs).anchor_accuracy hP B
    intro n hn
    exact (image_histogram hX hμ P.continuous.continuousOn n).min_bounds.2.trans
      (hb P (hs hP) n (zero_le_one.trans hn))

theorem StoppedGrids.pointwise_accuracy (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hK : IsCompact K) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ B ≥ (0 : ℝ), ∀ P ∈ K, ∀ n ≥ (1 : ℝ),
      let D := (Module.finrank ℝ Y : ℝ) + B
      (∀ q ≥ (0 : ℝ), ScaleDeviation n H (log J) C D (projectedGridEntropy μ P q n / n)
        (clippedScore H (log J) (stoppedEntropy b q) n P) (rootScore b R q n P)) ∧
      ScaleDeviation n H (log J) C D (projectedMinEntropy μ P n / n)
        (clippedScore H (log J) (stoppedMinEntropy b) n P) (peakRootScore b R n P) := by
  obtain ⟨B, hb, hu⟩ := s.subfamily_accuracy hp hK hX hμ
  refine ⟨B, hb, ?_⟩
  intro P hP n hn
  obtain ⟨hf, hi⟩ := hu {P} (Set.singleton_subset_iff.mpr hP) (Set.singleton_nonempty P)
  exact ⟨fun q hq => ((hf q hq).singleton hn).2, (hi.singleton hn).2⟩

end JointCap
