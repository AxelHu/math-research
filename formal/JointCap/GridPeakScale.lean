import JointCap.GridOneScale
import JointCap.PeakEntropy

/-! The peak test uses a single large finite order after choosing a
strictly excessive slope. No interchange of order and time limits occurs. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {a : Family V} {b : ℝ → Family V} {X : Set V} {R H J C d : ℝ}

theorem StoppedGrids.peak_formula (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hR : ∀ x ∈ X, ‖x‖ ≤ R) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hd : 0 ≤ d)
    (ht : Tendsto (infEntropyRate K (projectedMinEntropy μ)) atTop (𝓝 d)) :
    GridScaleFormula K H (log J) d (stoppedMinEntropy b) (peakRootScore b R) := by
  have hu (n : ℝ) (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v)
      (hr : ∀ P ∈ K, v < peakRootScore b R n P) : v ≤ d := by
    by_contra! hlt
    obtain ⟨q, hq, hsur⟩ := large_order hd hlt
    obtain ⟨δ, hδ, D, he⟩ := s.charge_floor ha hp hx hX hμ hR hK hn hq.le hv
      (s.peak_charges ha hp hn hr q hq)
    apply hsur.not_ge
    apply le_limit_of_entropy_floor hne ht ((q - 1) / q * D)
    intro P hP t _
    have hf : Near X P P δ := (near_linear X P).relax (by simpa using hδ.le)
    have hc := (image_histogram hX hμ P.continuous.continuousOn t).min_of_renyi hq
    apply le_trans _ hc
    rw [mul_div_right_comm (q - 1) v q, mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (he P hP P hf t)
      (div_pos (sub_pos.mpr hq) (zero_lt_one.trans hq)).le
  obtain ⟨hl, hg⟩ := (s.peak hp).formula hne hd ht hu
  exact ⟨hl, hg, fun n hn => ⟨(s.attained ha hp hne hn).2, peakRootScore_attained hne b R n⟩⟩

/-- The same family and constants as in the finite-order formula can
be supplied to this theorem. -/
theorem StoppedGrids.peak_one_scale (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hR : ∀ x ∈ X, ‖x‖ ≤ R) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperMinDimension μ P = d ∧ gridLowerMinDimension μ P = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerMinDimension μ Q ∧
        (d : EReal) ≤ gridUpperMinDimension μ Q) ∧
      GridScaleFormula K H (log J) d (stoppedMinEntropy b) (peakRootScore b R) := by
  obtain ⟨d, hd, hd', P, hP, hu, hl, hm, _, htK⟩ := peak_minimum ha hp ht hx hK hne hX hμ
  exact ⟨d, hd, hd', P, hP, hu, hl, hm, s.peak_formula ha hp hx hR hK hne hX hμ hd htK⟩

end JointCap
