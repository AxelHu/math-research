import JointCap.GridRange

/-! A finite upper bound for the dimension comes directly from counting
the occupied cells. The target may have dimension zero. -/

noncomputable section

open Real MeasureTheory Filter
open scoped Classical

namespace JointCap

theorem log_cubeCount_bound {B c n : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hn : 0 ≤ n) (d : ℕ) :
    log (cubeCount d c (B * exp n)) ≤ d * n + d * log (B / c + 2) := by
  have hN := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hB (exp_pos n).le) hc.le)
  have hs : (↑⌈B * exp n / c⌉₊ : ℝ) + 1 ≤ (B / c + 2) * exp n := by
    rw [mul_div_right_comm] at hN ⊢
    linarith only [hN, add_one_le_exp n, hn]
  have he := log_le_log (by positivity) hs
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, add_comm (log _)] at he
  rw [cubeCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one, log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem limsup_of_linear_ceiling {f : ℝ → ℝ} {d : ℝ} (C : ℝ)
    (h : ∀ n : ℝ, 0 ≤ n → f n ≤ d * n + C) :
    limsup (fun n : ℝ => ((f n / n : ℝ) : EReal)) atTop ≤ (d : EReal) := by
  by_contra! hlt
  obtain ⟨n, hn, _, hlarge⟩ := limsup_linear_surplus hlt C 0
  exact (h n hn).not_gt hlarge

variable {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {F : V → Y} {X : Set V} {q : ℝ}

theorem imageGrid_log_card_bound (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) :
    ∃ C : ℝ, ∀ n ≥ (0 : ℝ),
      log (occupiedLabels (cellProbability (μ.map F) (imageGrid Y n))).card ≤
        (Module.finrank ℝ Y : ℝ) * n + C := by
  let g := targetChart Y ∘ F
  let d := Module.finrank ℝ Y
  let c := cubeSide d
  have hg : ContinuousOn g X := (targetChart Y).continuous.comp_continuousOn hF
  obtain ⟨b, hb⟩ := Metric.isBounded_iff.mp (hX.image_of_continuousOn hg).isBounded
  let B := max b 0
  refine ⟨d * log (B / c + 2), ?_⟩
  intro n hn
  let m := cellProbability (μ.map F) (imageGrid Y n)
  have hd : ∀ y ∈ g '' X, ∀ z ∈ g '' X, dist y z ≤ B * exp n * exp (-n) := by
    intro y hy z hz
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    exact (hb hy hz).trans (le_max_left _ _)
  obtain ⟨hf, hs⟩ := cubeLabel_count (cubeSide_pos d) 0 hd
  rw [Fintype.card_fin] at hs
  have hm := image_histogram hX hμ hF n
  have hsub : (occupiedLabels m : Set _) ⊆ cubeLabel c n 0 '' (g '' X) := by
    intro z hz
    have hp : 0 < m z := (hm.mem z).mp hz
    have he := (gridPiece_measure hX.isClosed.measurableSet hμ hF n z).2
    have ho : (gridPiece X F n z).Nonempty := by
      by_contra! ha
      rw [ha, measureReal_empty] at he
      exact hp.ne he
    obtain ⟨x, hx, heq⟩ := ho
    exact ⟨g x, ⟨x, hx, rfl⟩, heq⟩
  have hcard := (Set.ncard_le_ncard hsub hf).trans hs
  rw [Set.ncard_coe_finset] at hcard
  exact (log_le_log hm.card_pos (Nat.cast_le.mpr hcard)).trans
    (log_cubeCount_bound (le_max_right _ _) (cubeSide_pos d) hn d)

theorem gridUpper_le_finrank [NormedSpace ℝ V] (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (P : V →L[ℝ] Y) (hq : 1 ≤ q) :
    gridUpperDimension μ P q ≤ ((Module.finrank ℝ Y : ℝ) : EReal) := by
  obtain ⟨C, hb⟩ := imageGrid_log_card_bound hX hμ P.continuous.continuousOn
  apply limsup_of_linear_ceiling (f := projectedGridEntropy μ P q) C
  intro n hn
  exact ((image_histogram hX hμ P.continuous.continuousOn n).entropy_le_log_card hq).trans (hb n hn)

end JointCap
