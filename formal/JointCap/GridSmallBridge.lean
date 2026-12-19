import JointCap.GridSmallLocal
import JointCap.GridSmallMinimum

/-! Both uses of reverse partitions reduce to a single local criterion.
For q < 1 the sign of the pressure denominator reverses the moment
inequality. This includes q = 0. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a : Family V} {q v R H J C : ℝ}

theorem one_le_moment_of_negative_pressure (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) {c : a.I → ℝ} (hq : q < 1)
    (h : blockPressure a c q v < 0) : 1 ≤ blockMoment a c q v := by
  rw [blockPressure, if_neg hq.ne, div_lt_iff_of_neg (sub_neg.mpr hq), zero_mul] at h
  by_contra! hl
  exact h.not_ge (log_nonpos (blockMoment_pos hp htotal c q v).le hl.le)

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)} {X : Set V} {b : ℝ → Family V}

theorem SmallLocalCriterion.charges (hl : SmallLocalCriterion μ K X q)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH : 0 ≤ H) (ht : ∀ i, a.duration i ≤ H) (hq : q < 1) :
    SmallChargeCriterion a μ K X R q := by
  intro n hn c hc v hv h
  apply hl v hv
  intro P hP
  obtain ⟨d, hd, he⟩ := h P hP
  have ht' := hc.duration ht ((neg_nonpos.mpr hH).trans (zero_le_one.trans hn))
  exact ⟨c, hc.valid ha, hc.preserves hx, hc.pos hp, R, hR, hr, n, hn, fun i => (ht' i).1,
    d, hd, one_le_moment_of_negative_pressure (hc.pos hp) (hc.valid ha).total hq he⟩

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsProbabilityMeasure μ]

theorem SmallLocalCriterion.surplus (hl : SmallLocalCriterion μ K X q)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1) :
    SmallSurplus μ K X q := by
  intro v hv hd
  obtain ⟨R, H, w, hR, hr, hH, ht', hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ hq hd
  have hw' := hv.trans hw.le
  refine ⟨w, hw, hl w hw' ?_⟩
  intro P hP
  obtain ⟨n, hn, c, hc, _, _, hJ, hb, he⟩ := hg P hP
  have hs := (neg_nonpos.mpr hH).trans (zero_le_one.trans hn)
  obtain ⟨d, had, hpr⟩ := stopped_pressure ha hp hc ht' hs hJ hb hw' he
  exact ⟨c, hc.valid ha, hc.preserves hx, hc.pos hp, R, zero_lt_one.trans_le hR, hr,
    n, hn, fun i => (hc.duration ht' hs i).1, d, had,
    one_le_moment_of_negative_pressure (hc.pos hp) (hc.valid ha).total hq' hpr⟩

theorem SmallLocalCriterion.entropy_floor (hl : SmallLocalCriterion μ K X q)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ D : ℝ, UniformEntropyFloor μ K X δ q w D := by
  obtain ⟨w, hw, δ, hδ, T, he⟩ := hl.surplus ha hp ht hx hK hne hX hμ hq hq' v hv hd
  exact ⟨w, hw, δ, hδ, w * T, he.entropy_floor hX hμ hq'⟩

theorem StoppedGrids.small_one_scale_of_local (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1)
    (hl : SmallLocalCriterion μ K X q) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (Module.finrank ℝ Y : ℝ) ∧ ∃ P ∈ K,
      gridUpperDimension μ P q = d ∧ gridLowerDimension μ P q = d ∧
      (∀ Q ∈ K, (d : EReal) ≤ gridLowerDimension μ Q q ∧
        (d : EReal) ≤ gridUpperDimension μ Q q) ∧
      GridScaleFormula K H (log J) d (stoppedEntropy b q) (rootScore b R q) :=
  s.small_one_scale ha hp hne hX hμ hq hq'
    (hl.surplus ha hp ht hx hK hne hX hμ hq hq')
    (hl.charges ha hp hx hR hr s.time s.duration hq')

end JointCap
